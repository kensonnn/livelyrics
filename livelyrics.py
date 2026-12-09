"""
LiveLyrics - always-on-top live lyrics for music playing around you.

Listens through the default microphone (continuously), identifies the song with
Shazam, fetches synced lyrics from LRCLIB and shows them in a floating,
resizable, Spotify-style window.

Controls
  Drag background ............ move window
  Drag right/bottom edge ..... resize (make it portrait, landscape, anything)
  Right click / ... button ... Settings, Quit
  Up / Down .................. nudge lyric timing +/- 0.5 s
  + / - (or Ctrl+wheel) ...... font size
  R .......................... re-listen right now
  S .......................... settings (speed, sync, opacities, size, layout)
  Esc ........................ quit
"""
import asyncio
import io
import base64
import hashlib
import json
import math
import os
import secrets
import shutil
import sys
import threading
import time
import wave
import webbrowser
from bisect import bisect_right
from collections import deque
from http.server import BaseHTTPRequestHandler, HTTPServer
from urllib.parse import parse_qs, urlparse, urlencode

import numpy as np
import requests
from PySide6 import QtCore, QtGui, QtWidgets
from PySide6.QtCore import QPointF, QRectF, Qt

# --------------------------------------------------------------- tunables
SHAZAM_RATE = 16000
PERIODIC_WINDOW = 5.5      # seconds of audio used for routine checks
MIN_NEW_AUDIO = 2.0        # after a suspected change, wait for this much new audio
RETRY_EVERY = 1.0          # retry gap after a failed post-change attempt
MAX_CUT_TRIES = 7   # beat-only intros may need several tries with longer audio
MISSES_BEFORE_CLEAR = 3
SILENCE_RMS = 0.0006      # very low on purpose: quiet, mellow songs must still count
SPEC_CHANGE_THRESHOLD = 0.35   # spectral-shape distance that suggests a new song
FAST_CHANGE_THRESHOLD = 0.55     # abrupt jump = skip / hard cut
GAP_RATIO = 0.25               # a "gap" is audio quieter than this x normal level
UA = {"User-Agent": "LiveLyrics/2.0 (personal desktop overlay)"}

SETTINGS_PATH = os.path.join(
    os.environ.get("APPDATA", os.path.expanduser("~")), "LiveLyrics", "settings.json")
APP_VERSION = 2   # bumped on every release; the launcher compares this to decide whether to update

DEFAULTS = {"w": 400, "h": 620, "x": None, "y": 60, "font": 20,
            "text_alpha": 1.0,    # lyrics opacity
            "bg_alpha": 0.92,     # background opacity
            "align": "left",
            "radius": 18,         # corner roundness in pixels
            "title_color": "#4da3ff", "artist_color": "#9aa3b8", "lyrics_color": "#ffffff",
            "bg_top": "#1c2f6b", "bg_bottom": "#0a0e1f",
            "hide_on_change": True,
            "skip_assist": True,   # notice skips from sudden sound changes (never dims the window)
            "source": "auto",     # auto | spotify | audio
            "spotify_client_id": "",
            "other_lines": 0.7,   # brightness of the lines around the current one
            "interval": 2.0,      # seconds between song checks
            "sync_delay": 0.0}    # seconds; + shows lyrics earlier, - later
cfg = {"interval": DEFAULTS["interval"], "hide": True, "skip_assist": True, "source": "auto"}   # read live by the listener thread

state_lock = threading.Lock()
state = {
    "status": "Listening...",
    "title": "", "artist": "",
    "lyrics": [],          # [(seconds, text)]
    "plain": False,
    "anchor": None,        # time.time() at which the song position was 0
    "key": None,
    "manual_offset": 0.0,
    "duration": None,      # song length in seconds (from the lyrics service / Spotify)
    "paused_at": None,     # song position (s) while Spotify is paused, else None
    "hidden": False,       # a gap was heard; hide old lyrics until confirmed
    "running": True,
    "gen": 0,              # bumps on every song switch
}


# ------------------------------------------------------------------ lyrics
def parse_lrc(text):
    import re
    out = []
    for line in text.splitlines():
        m = re.match(r"^\s*\[(\d+):(\d+(?:\.\d+)?)\](.*)$", line)
        if m:
            out.append((int(m.group(1)) * 60 + float(m.group(2)), m.group(3).strip()))
    out.sort(key=lambda x: x[0])
    if out and out[0][0] > 1.0:
        out.insert(0, (0.0, ""))   # intro shows as a music note
    return out




def _lrclib(path, params):
    try:
        r = requests.get("https://lrclib.net/api/" + path, params=params, headers=UA, timeout=10)
        return r.json() if r.status_code == 200 else None
    except Exception:
        return None


def _pick(data):
    """Turn an LRCLIB record into (lines, synced, duration)."""
    if not data:
        return None
    try:
        dur = float(data.get("duration")) if data.get("duration") else None
    except (TypeError, ValueError):
        dur = None
    if data.get("syncedLyrics"):
        return parse_lrc(data["syncedLyrics"]), True, dur
    if data.get("plainLyrics"):
        return [(0.0, l) for l in data["plainLyrics"].splitlines()], False, dur
    return None


def fetch_lyrics(title, artist, album=None, duration=None):
    """Return (lines, synced_flag, duration_seconds_or_None). Both endpoints run in parallel."""
    params = {"track_name": title, "artist_name": artist}
    exact_params = dict(params)
    if album:
        exact_params["album_name"] = album
    if duration:
        exact_params["duration"] = int(round(duration))
    out = {}

    def run(name, path):
        out[name] = _lrclib(path, exact_params if name == "get" else params)
    threads = [threading.Thread(target=run, args=("get", "get")),
               threading.Thread(target=run, args=("search", "search"))]
    for t in threads:
        t.start()
    for t in threads:
        t.join(12)
    exact = _pick(out.get("get"))
    if exact:
        return exact
    results = out.get("search") or []
    if isinstance(results, list):
        for rec in sorted(results, key=lambda x: not x.get("syncedLyrics")):
            got = _pick(rec)
            if got:
                return got
    return [], False, None


# ------------------------------------------------------- microphone + change
class Mic:
    """Continuous capture with a rolling buffer and a cheap song-change detector."""

    def __init__(self):
        import sounddevice as sd
        self.sd = sd
        dev = sd.query_devices(kind="input")
        self.sr = int(dev["default_samplerate"])
        self.block = int(self.sr * 0.1)
        self.win = np.hanning(self.block)
        freqs = np.fft.rfftfreq(self.block, 1.0 / self.sr)
        edges = np.geomspace(100, 8000, 21)
        idx = np.unique(np.searchsorted(freqs, edges))
        self.band_idx = idx[:-1]
        self.band_end = idx[-1]
        self.blocks = deque()          # (t_end, float32 array)
        self.feat = deque(maxlen=100)  # (t, rms, vec)
        self.lock = threading.Lock()
        self.pending = None
        self.cool_until = 0.0
        self.latency = 0.1
        self.stream = None

    def start(self):
        self.stream = self.sd.InputStream(
            channels=1, samplerate=self.sr, blocksize=self.block,
            dtype="float32", callback=self._cb)
        self.stream.start()
        try:
            self.latency = float(self.stream.latency)
        except Exception:
            pass

    def _cb(self, indata, frames, t, status):
        x = indata[:, 0].copy()
        now = time.time() - self.latency
        with self.lock:
            self.blocks.append((now, x))
            while len(self.blocks) > 220:   # ~22 s
                self.blocks.popleft()
        try:
            if len(x) == self.block:
                self._analyze(x, now)
        except Exception:
            pass

    def _analyze(self, x, now):
        rms = float(np.sqrt(np.mean(x * x)))
        power = np.abs(np.fft.rfft(x * self.win)) ** 2
        bands = np.add.reduceat(power[:self.band_end], self.band_idx)
        v = np.log10(bands + 1e-10)
        v = v - v.mean()
        self.feat.append((now, rms, v))
        if now < self.cool_until:
            return
        # fast path (experimental, off by default): a sudden jump within ~0.3 s
        if cfg["skip_assist"] and len(self.feat) >= 16:
            ff = list(self.feat)
            a = np.mean([e[2] for e in ff[-3:]], axis=0)
            b = np.mean([e[2] for e in ff[-13:-3]], axis=0)
            fast = float(np.linalg.norm(a - b) / math.sqrt(len(a)))
            if fast > FAST_CHANGE_THRESHOLD:
                self.pending = (now - 0.6, False, False)
                self.cool_until = now + 8.0
                log(f"sound trigger (fast jump {fast:.2f})")
                return
        if len(self.feat) < 70:
            return
        f = list(self.feat)
        recent, older = f[-12:], f[-70:-12]
        mr = np.mean([e[2] for e in recent], axis=0)
        mo = np.mean([e[2] for e in older], axis=0)
        dist = float(np.linalg.norm(mr - mo) / math.sqrt(len(mr)))
        old_rms = float(np.median([e[1] for e in older]))

        gap, gap_end_t = False, now
        if old_rms > 0.001:
            run, best, best_end = 0, 0, now
            for t_, r_, _ in f[-30:]:
                if r_ < GAP_RATIO * old_rms:
                    run += 1
                    if run > best:
                        best, best_end = run, t_
                else:
                    run = 0
            recovered = np.mean([e[1] for e in f[-3:]]) > 0.6 * old_rms
            gap = best >= 3 and recovered
            gap_end_t = best_end

        if gap:
            self.pending = (gap_end_t - 0.3, False, False)
            self.cool_until = now + 8.0
            log(f"sound trigger (silence gap, dist {dist:.2f})")
        elif cfg["skip_assist"] and dist > SPEC_CHANGE_THRESHOLD:
            self.pending = (now - 1.5, False, False)
            self.cool_until = now + 8.0
            log(f"sound trigger (spectral change {dist:.2f})")

    def force_check(self, strong=False, manual=False):
        # manual = the user pressed N: only audio from "now" on counts, and we trust them
        self.pending = (time.time() - (0.2 if manual else 4.0 if not strong else 0.6),
                        strong, manual)

    def pop_change(self):
        p, self.pending = self.pending, None
        return p

    def _collect(self, selector):
        with self.lock:
            blocks = list(self.blocks)
        chosen = selector(blocks)
        if not chosen:
            return None, 0.0
        audio = np.concatenate([b[1] for b in chosen])
        start = chosen[-1][0] - len(audio) / self.sr
        return audio, start

    def get_last(self, secs):
        n = int(secs * 10)
        return self._collect(lambda b: b[-n:])

    def get_since(self, t_cut, max_secs):
        n = int(max_secs * 10)
        return self._collect(lambda b: [x for x in b if x[0] > t_cut][-n:])


def to_wav(audio, sr):
    n = int(len(audio) * SHAZAM_RATE / sr)
    if n < int(SHAZAM_RATE * 1.6):
        return None
    k = max(1, int(round(sr / SHAZAM_RATE)))
    if k > 1:                                   # simple anti-alias filter before resampling
        audio = np.convolve(audio, np.ones(k, dtype=np.float32) / k, mode="same")
    res = np.interp(np.linspace(0, len(audio) - 1, n), np.arange(len(audio)), audio)
    peak = float(np.max(np.abs(res)))
    if peak > 1e-4:
        res = res * min(0.9 / peak, 120.0)   # boost quiet recordings
    pcm = (np.clip(res, -1, 1) * 32767).astype("<i2")
    buf = io.BytesIO()
    with wave.open(buf, "wb") as w:
        w.setnchannels(1)
        w.setsampwidth(2)
        w.setframerate(SHAZAM_RATE)
        w.writeframes(pcm.tobytes())
    return buf.getvalue()


LOG_PATH = os.path.join(os.path.dirname(SETTINGS_PATH), "log.txt")
last_error = {"msg": None}
last_info = {"rms": 0.0, "secs": 0.0}
_log_t = {}


def log_throttled(key, msg, gap=10.0):
    now = time.time()
    if now - _log_t.get(key, 0.0) >= gap:
        _log_t[key] = now
        log(msg)


def log(msg):
    """Tiny diagnostics file (%APPDATA%\\LiveLyrics\\log.txt) so problems can be traced."""
    try:
        os.makedirs(os.path.dirname(LOG_PATH), exist_ok=True)
        if os.path.exists(LOG_PATH) and os.path.getsize(LOG_PATH) > 200_000:
            os.remove(LOG_PATH)
        with open(LOG_PATH, "a", encoding="utf-8") as f:
            f.write(time.strftime("%Y-%m-%d %H:%M:%S ") + msg + "\n")
    except Exception:
        pass


async def identify(shazam, audio, sr):
    """Return (key, title, artist, offset) or None. Network/Shazam errors go to last_error."""
    if audio is None or len(audio) < sr * 1.8:
        return None
    rms = float(np.sqrt(np.mean(audio * audio)))
    last_info.update(rms=rms, secs=len(audio) / sr)
    if rms < SILENCE_RMS:
        return None
    wav = to_wav(audio, sr)
    if not wav:
        return None
    try:
        res = await shazam.recognize(wav)
    except Exception as e:
        last_error["msg"] = f"{type(e).__name__}: {e}"
        return None
    last_error["msg"] = None
    if not isinstance(res, dict):
        return None
    track, matches = res.get("track"), res.get("matches") or []
    if not track or not matches:
        return None
    return (track.get("key"), track.get("title", ""), track.get("subtitle", ""),
            float(matches[0].get("offset", 0.0)))


def clear_song(status="Listening..."):
    with state_lock:
        state.update(status=status, title="", artist="", lyrics=[], anchor=None,
                     key=None, hidden=False, duration=None, paused_at=None,
                     gen=state["gen"] + 1)


def norm_name(text):
    """'TV Off (Remastered 2020)' and 'tv off' count as the same song."""
    import re
    text = re.sub(r"\(.*?\)|\[.*?\]|-\s*(remaster|live|single|radio|version).*$", "",
                  (text or "").lower())
    return re.sub(r"[^a-z0-9]+", "", text)


# a song we already know is only dropped / replaced with solid evidence:
HOLD_SECONDS = 25.0       # no match for this long before we give up on the known song
SWITCH_CONFIRMATIONS = 2  # a *different* song must be reported this many times in a row
END_LEAD = 4.0            # start paying attention this many seconds before the song should end
STABLE_INTERVAL = 4.0     # routine check interval once a song is confirmed (skips, ends and
                          # the N key trigger instant checks anyway; this also spares Shazam)
SAME_RETRIES = 5          # "still the same song" answers tolerated after a skip / the end
END_MSG = "Song ended - looking for the next one..."
SKIP_MSG = "Looking for the new song..."
NET_MSG = "Can't reach Shazam - retrying..."
QUIET_MSG = "No sound picked up - check your microphone"


async def listen_session(mic):
    from shazamio import Shazam
    shazam = Shazam()
    confirm = misses = cut_tries = fails = end_same = 0
    last_try = last_ok = 0.0
    t_cut = None
    manual = False
    cand_key, cand_n = None, 0
    ended_gen = -1          # song (gen) for which the "it should be over now" timer already fired
    stale_key = None        # a song we already rejected once as "that has finished already"
    near_end = ended = False

    def holding():
        """True while we should keep trusting the song that is already on screen."""
        return state["key"] is not None and not ended and time.time() - last_ok < HOLD_SECONDS

    while state["running"]:
        now = time.time()

        if spotify_driving():            # Spotify tells us exactly what is playing
            mic.pop_change()
            t_cut, manual, cand_key, cand_n, misses = None, False, None, 0, 0
            await asyncio.sleep(0.3)
            continue

        # --- song-length timer: when the song should be over, go and look for the next one
        with state_lock:
            anchor, dur, lines_, key_, gen_, paused_ = (
                state["anchor"], state["duration"], state["lyrics"], state["key"],
                state["gen"], state["paused_at"])
        end_t = None
        if anchor is not None and key_ is not None and paused_ is None:
            if dur:
                end_t = anchor + dur
            elif lines_:
                end_t = anchor + lines_[-1][0] + 20.0     # no length known: last lyric + outro
        near_end = end_t is not None and now >= end_t - END_LEAD
        ended = end_t is not None and now >= end_t + 1.0
        if near_end and ended_gen != gen_:
            ended_gen = gen_
            t_cut = max(end_t + 0.2, now - 12.0)          # only audio after the end counts
            cut_tries, last_try, end_same = 0, 0.0, 0
            cand_key, cand_n = None, 0
            log(f"song timer fired for {state['title']!r} (duration {dur})")
            with state_lock:
                state["hidden"] = True
                state["status"] = END_MSG

        # --- change hints from the microphone (or the N / R keys)
        ch = mic.pop_change()
        if ch:
            t_cut, strong, man = ch
            cut_tries, last_try, end_same = 0, 0.0, 0
            if man:
                manual = True
                cand_key, cand_n = None, 0
                log("N pressed: looking for a new song")
                with state_lock:
                    state["hidden"] = True
                    state["status"] = SKIP_MSG
            elif strong and cfg["hide"]:
                with state_lock:
                    state["hidden"] = True

        if t_cut is not None:
            if now - t_cut < MIN_NEW_AUDIO or now - last_try < RETRY_EVERY:
                await asyncio.sleep(0.1)
                continue
            audio, start = mic.get_since(t_cut, 12)   # sample grows with every retry
        else:
            if confirm >= 2 and state["key"] is not None and not near_end:
                gap = max(cfg["interval"], STABLE_INTERVAL)
            elif near_end:
                gap = 1.0
            else:
                gap = cfg["interval"]
            if now - last_try < gap:
                await asyncio.sleep(0.1)
                continue
            # sparse intros (just beat / pads) need more audio: grow the sample on every miss
            window = PERIODIC_WINDOW + 2.5 * (misses % 4)       # 5.5 / 8 / 10.5 / 13, then repeat
            audio, start = mic.get_last(window)

        last_try = time.time()
        found = await identify(shazam, audio, mic.sr)
        if spotify_driving():            # Spotify took over while we were listening
            continue

        # --- Shazam itself failed (offline / rate limited): say so and back off
        if found is None and last_error["msg"]:
            fails += 1
            if fails in (1, 5, 20) or fails % 50 == 0:
                log(f"Shazam error #{fails}: {last_error['msg']}")
            with state_lock:
                if not state["title"]:
                    state["status"] = NET_MSG
            await asyncio.sleep(min(2.0 * fails, 20.0))
            last_try = time.time()
            continue
        if found is None and not last_error["msg"]:
            log_throttled("nomatch", f"no match: heard {last_info['secs']:.1f}s at level "
                          f"{last_info['rms']:.4f}" + (" (very quiet!)" if last_info["rms"] < 0.002 else ""))
            with state_lock:
                if not state["title"]:
                    state["status"] = QUIET_MSG if last_info["rms"] < 0.002 else "Listening..."
        elif found is not None:
            with state_lock:
                if state["status"] == QUIET_MSG:
                    state["status"] = "" if state["title"] else "Listening..."
        if fails:
            log(f"Shazam OK again after {fails} errors")
            fails = 0
            with state_lock:
                if state["status"] == NET_MSG:
                    state["status"] = "" if state["title"] else "Listening..."

        if not found:
            # e.g. an instrumental break: keep the current song and its lyrics clock running
            if t_cut is not None:
                cut_tries += 1
                if cut_tries >= MAX_CUT_TRIES:
                    t_cut = None
                    confirm = 0
                    if manual:
                        manual = False
                        clear_song()                 # the user said it changed: don't revert
                    elif holding():
                        with state_lock:
                            state["hidden"] = False
                    else:
                        clear_song()
            else:
                misses += 1
                if misses >= MISSES_BEFORE_CLEAR and state["key"] is not None and not holding():
                    clear_song()
            continue

        misses = 0
        key, title, artist, offset = found
        new_anchor = start - offset
        with state_lock:
            cur_key, cur_title, cur_artist = state["key"], state["title"], state["artist"]
            old_anchor = state["anchor"]
        same = cur_key is not None and (
            cur_key == key or
            (norm_name(title) == norm_name(cur_title) and
             norm_name(artist) == norm_name(cur_artist)))

        if same:
            # after a skip / past the expected end, "same song" is suspicious: look a few more
            # times using only the newest audio before believing it
            if (manual or ended) and t_cut is not None and end_same < SAME_RETRIES:
                end_same += 1
                continue
            confirm += 1
            cand_key, cand_n = None, 0
            t_cut = None
            manual = False
            end_same = 0
            last_ok = time.time()
            with state_lock:
                state["hidden"] = False
                if state["status"] in (END_MSG, SKIP_MSG):
                    state["status"] = ""
                if old_anchor is None or abs(new_anchor - old_anchor) > 1.0:
                    state["anchor"] = new_anchor
                else:
                    state["anchor"] = old_anchor * 0.7 + new_anchor * 0.3
            continue

        # a different song was reported
        need = 1 if (near_end or manual or t_cut is not None) else SWITCH_CONFIRMATIONS
        if cur_key is not None:
            cand_n = cand_n + 1 if cand_key == key else 1
            cand_key = key
            if cand_n < need:
                # not convinced yet (could be a quiet / instrumental part): look again at once
                last_try = 0.0                   # no dimming here: a stray answer is common
                continue

        confirm = 0
        t_cut = None
        manual = False
        end_same = 0
        cand_key, cand_n = None, 0
        last_ok = time.time()
        log(f"now playing: {title!r} - {artist!r}")
        with state_lock:
            state.update(status="Finding lyrics...", title=title, artist=artist,
                         lyrics=[], anchor=new_anchor, key=key, hidden=False,
                         manual_offset=0.0, duration=None, paused_at=None, gen=state["gen"] + 1)
        lines, synced, duration = await asyncio.to_thread(fetch_lyrics, title, artist)

        # Shazam answers a moment after it heard the audio. If that song would already be over
        # by now, the answer is stale (the next song has started): throw it away and re-listen.
        pos_now = time.time() - new_anchor
        if duration and pos_now > duration + 12.0 and key != stale_key:
            stale_key = key
            log(f"stale result {title!r}: position {pos_now:.0f}s > length {duration:.0f}s")
            clear_song()
            confirm = 0
            last_ok = 0.0
            t_cut, cut_tries, last_try = time.time() - 1.0, 0, 0.0
            continue
        log(f"lyrics for {title!r}: {len(lines)} lines, length {duration}, position {pos_now:.0f}s")
        with state_lock:
            if state["key"] == key:
                state["duration"] = duration
                state["lyrics"] = lines
                state["plain"] = not synced
                state["status"] = "" if lines else "No lyrics found"


async def listen_loop(mic):
    """Never lets the listener die: any unexpected error is logged and the session restarts."""
    import traceback
    while state["running"]:
        try:
            await listen_session(mic)
        except Exception as e:
            log("listener crashed, restarting: " + traceback.format_exc())
            with state_lock:
                if not state["title"]:
                    state["status"] = f"Error ({type(e).__name__}) - restarting..."
            await asyncio.sleep(2.0)


def start_listener(mic):
    def runner():
        while state["running"]:
            try:
                asyncio.run(listen_loop(mic))
            except BaseException as e:           # last line of defence
                log(f"listener thread error: {e!r}")
                time.sleep(1.0)
    threading.Thread(target=runner, daemon=True).start()


# ------------------------------------------------------------------ Spotify
SPOTIFY_PORT = 8888
SPOTIFY_REDIRECT = f"http://127.0.0.1:{SPOTIFY_PORT}/callback"
SPOTIFY_SCOPES = "user-read-currently-playing user-read-playback-state"
TOKEN_PATH = os.path.join(os.path.dirname(SETTINGS_PATH), "spotify.json")
DASHBOARD_URL = "https://developer.spotify.com/dashboard"


class Spotify:
    """Link to a Spotify account (Authorization Code + PKCE, no client secret needed).
    Reads what is playing on ANY of your devices, so the song, skips, pauses and seeking are
    known exactly - no listening needed while Spotify is playing."""

    def __init__(self):
        self.client_id = ""
        self.tokens = {}
        self.status = "Not connected"
        self.active = False            # Spotify is currently the source of truth
        self.last_playing = 0.0
        self.idle_since = time.time()
        self.wake = threading.Event()
        self.busy = False
        self._load()

    # ---- token storage
    def _load(self):
        try:
            with open(TOKEN_PATH, "r", encoding="utf-8") as f:
                self.tokens = json.load(f)
            if self.tokens.get("refresh_token"):
                self.status = "Connected"
        except Exception:
            self.tokens = {}

    def _save(self):
        try:
            os.makedirs(os.path.dirname(TOKEN_PATH), exist_ok=True)
            tmp = TOKEN_PATH + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(self.tokens, f)
            os.replace(tmp, TOKEN_PATH)
        except Exception:
            pass

    def connected(self):
        return bool(self.tokens.get("refresh_token"))

    def disconnect(self):
        self.tokens = {}
        self.active = False
        try:
            os.remove(TOKEN_PATH)
        except OSError:
            pass
        self.status = "Not connected"

    def _store(self, j):
        self.tokens["access_token"] = j["access_token"]
        if j.get("refresh_token"):
            self.tokens["refresh_token"] = j["refresh_token"]
        self.tokens["expires_at"] = time.time() + float(j.get("expires_in", 3600)) - 30
        self._save()

    def _refresh(self):
        r = requests.post("https://accounts.spotify.com/api/token", timeout=15, data={
            "grant_type": "refresh_token", "refresh_token": self.tokens.get("refresh_token", ""),
            "client_id": self.client_id})
        if r.status_code == 200:
            self._store(r.json())
            return True
        err = ""
        try:
            err = r.json().get("error", "")
        except Exception:
            pass
        if err == "invalid_grant":
            self.disconnect()
            self.status = "Spotify session expired - press Connect again"
        else:
            self.status = f"Spotify token error ({r.status_code})"
        return False

    # ---- one-time login in the browser
    def connect(self):
        if self.busy:
            return
        if not self.client_id:
            self.status = "Paste your Spotify Client ID first"
            return
        self.busy = True
        self.status = "Waiting for you to approve in your browser..."
        threading.Thread(target=self._auth_flow, daemon=True).start()

    def _auth_flow(self):
        try:
            verifier = secrets.token_urlsafe(64)
            challenge = base64.urlsafe_b64encode(
                hashlib.sha256(verifier.encode()).digest()).rstrip(b"=").decode()
            nonce = secrets.token_urlsafe(16)
            result = {}

            class Handler(BaseHTTPRequestHandler):
                def do_GET(h):
                    u = urlparse(h.path)
                    if u.path != "/callback":
                        h.send_response(404)
                        h.end_headers()
                        return
                    q = parse_qs(u.query)
                    result["code"] = q.get("code", [None])[0]
                    result["error"] = q.get("error", [None])[0]
                    result["state"] = q.get("state", [None])[0]
                    ok = bool(result["code"])
                    body = ("<html><body style='font-family:Segoe UI,sans-serif;background:#14192e;"
                            "color:#e6ecff;text-align:center;padding-top:80px'><h2>%s</h2>"
                            "<p>You can close this tab and go back to LiveLyrics.</p></body></html>"
                            % ("Spotify connected" if ok else "Spotify was not connected")).encode()
                    h.send_response(200)
                    h.send_header("Content-Type", "text/html; charset=utf-8")
                    h.end_headers()
                    h.wfile.write(body)

                def log_message(h, *a):
                    pass

            server = HTTPServer(("127.0.0.1", SPOTIFY_PORT), Handler)
            server.timeout = 1.0
            url = "https://accounts.spotify.com/authorize?" + urlencode({
                "response_type": "code", "client_id": self.client_id,
                "scope": SPOTIFY_SCOPES, "redirect_uri": SPOTIFY_REDIRECT,
                "code_challenge_method": "S256", "code_challenge": challenge, "state": nonce})
            webbrowser.open(url)
            deadline = time.time() + 240
            while not result and time.time() < deadline:
                server.handle_request()
            server.server_close()

            if not result:
                self.status = "Timed out waiting for approval - press Connect to try again"
            elif result.get("error") or not result.get("code"):
                self.status = f"Spotify said: {result.get('error') or 'no code'}"
            elif result.get("state") != nonce:
                self.status = "Login check failed - press Connect to try again"
            else:
                r = requests.post("https://accounts.spotify.com/api/token", timeout=15, data={
                    "grant_type": "authorization_code", "code": result["code"],
                    "redirect_uri": SPOTIFY_REDIRECT, "client_id": self.client_id,
                    "code_verifier": verifier})
                j = r.json() if r.content else {}
                if r.status_code == 200:
                    self._store(j)
                    self.status = "Connected"
                    log("Spotify connected")
                    self.wake.set()
                else:
                    self.status = "Spotify refused: " + str(j.get("error_description")
                                                            or j.get("error") or r.status_code)
        except OSError as e:
            self.status = f"Could not use port {SPOTIFY_PORT} ({e.strerror or e})"
        except Exception as e:
            self.status = f"Login failed ({type(e).__name__})"
            log(f"Spotify login failed: {e!r}")
        finally:
            self.busy = False

    # ---- polling what is playing
    def poll_forever(self):
        while state["running"]:
            wait = 3.0
            try:
                if cfg["source"] == "audio" or not self.connected() or not self.client_id:
                    self.active = False
                else:
                    wait = self.poll_once(cfg["source"])
            except Exception as e:
                self.status = f"Spotify error: {type(e).__name__}"
                log_throttled("sp_err", f"Spotify poll error: {e!r}", 30)
                wait = 5.0
            self.wake.wait(wait)
            self.wake.clear()

    def _idle(self, src, now, text):
        self.status = text
        self.active = (now - self.last_playing) < 10.0 or src == "spotify"
        if src == "spotify" and now - self.idle_since > 8.0:
            with state_lock:
                mine = (state["key"] or "").startswith("sp:")
            if mine:
                clear_song("Nothing playing on Spotify")

    def poll_once(self, src):
        if time.time() >= self.tokens.get("expires_at", 0):
            if not self._refresh():
                return 10.0
        t0 = time.time()
        r = requests.get("https://api.spotify.com/v1/me/player/currently-playing",
                         headers={"Authorization": "Bearer " + self.tokens.get("access_token", "")},
                         timeout=6)
        now = time.time()
        rtt = now - t0
        if r.status_code == 204:
            self._idle(src, now, "Connected - nothing playing on Spotify")
            return 3.0
        if r.status_code == 401:
            self.tokens["expires_at"] = 0
            return 0.3
        if r.status_code == 429:
            self.status = "Spotify is rate limiting - waiting a moment"
            try:
                return float(r.headers.get("Retry-After", "5")) + 1.0
            except ValueError:
                return 6.0
        if r.status_code == 403:
            self.active = False
            self.status = ("Spotify refused access - the app's owner needs Premium and your "
                           "account must be added in the developer dashboard")
            return 15.0
        if r.status_code != 200:
            self.status = f"Spotify error {r.status_code}"
            return 5.0

        j = r.json() or {}
        item = j.get("item")
        if not item or j.get("currently_playing_type") != "track":
            self._idle(src, now, "Connected - an ad or podcast is playing")
            return 2.0

        playing = bool(j.get("is_playing"))
        progress = (j.get("progress_ms") or 0) / 1000.0
        self.idle_since = now
        if playing:
            self.last_playing = now
        self.active = playing or (now - self.last_playing) < 10.0 or src == "spotify"
        self.status = "Connected - playing" if playing else "Connected - paused"

        key = "sp:" + str(item.get("id") or item.get("uri") or item.get("name"))
        name = item.get("name", "")
        names = [a.get("name", "") for a in (item.get("artists") or [])]
        artist_show = ", ".join(n for n in names if n)
        artist_q = names[0] if names else ""
        album = (item.get("album") or {}).get("name")
        dur = (item.get("duration_ms") or 0) / 1000.0 or None
        pos = progress + (rtt / 2.0 if playing else 0.0)
        anchor = now - pos

        with state_lock:
            same = state["key"] == key or (
                state["key"] is not None and norm_name(name) == norm_name(state["title"])
                and norm_name(artist_q) in norm_name(state["artist"]))
            if same:
                state["key"] = key
                old = state["anchor"]
                if playing:
                    if old is None or abs(anchor - old) > 0.4:      # seek or drift: snap
                        state["anchor"] = anchor
                    else:
                        state["anchor"] = old * 0.8 + anchor * 0.2
                    state["paused_at"] = None
                else:
                    state["paused_at"] = progress
                state["hidden"] = False
                if state["status"] in (END_MSG, SKIP_MSG, QUIET_MSG, NET_MSG, "Listening..."):
                    state["status"] = ""
                if dur:
                    state["duration"] = dur
            else:
                state.update(status="Finding lyrics...", title=name, artist=artist_show,
                             lyrics=[], anchor=anchor, key=key, hidden=False, manual_offset=0.0,
                             duration=dur, paused_at=None if playing else progress,
                             gen=state["gen"] + 1)
        if not same:
            log(f"Spotify: now playing {name!r} - {artist_show!r} at {pos:.0f}s")
            threading.Thread(target=self._lyrics, args=(key, name, artist_q, album, dur),
                             daemon=True).start()
        return 1.0 if playing else 2.0

    def _lyrics(self, key, name, artist, album, dur):
        lines, synced, d = fetch_lyrics(name, artist, album, dur)
        with state_lock:
            if state["key"] == key:
                state["lyrics"] = lines
                state["plain"] = not synced
                state["status"] = "" if lines else "No lyrics found"
                if d and not state["duration"]:
                    state["duration"] = d


SP = Spotify()


def spotify_driving():
    """True while Spotify (not the microphone) decides what song is on screen."""
    src = cfg["source"]
    if src == "audio":
        return False
    if src == "spotify":
        return SP.connected()
    return SP.active


# ---------------------------------------------------------------- settings
def load_settings():
    s = dict(DEFAULTS)
    try:
        with open(SETTINGS_PATH, "r", encoding="utf-8") as f:
            saved = json.load(f)
        if "alpha" in saved and "bg_alpha" not in saved:   # settings from older version
            saved["bg_alpha"] = saved["alpha"]
        saved.pop("alpha", None)
        s.update(saved)
    except Exception:
        pass
    return sanitize_settings(s)


def sanitize_settings(s):
    """Keep every value valid, so a hand-edited or damaged file can't break the app."""
    def num(key, lo, hi, cast=float):
        try:
            s[key] = cast(max(lo, min(hi, float(s[key]))))
        except Exception:
            s[key] = DEFAULTS[key]
    num("font", 10, 60, int)
    num("radius", 0, 40, int)
    num("text_alpha", 0.2, 1.0)
    num("bg_alpha", 0.0, 1.0)
    num("interval", 1.0, 10.0)
    num("sync_delay", -5.0, 5.0)
    num("other_lines", 0.15, 1.0)
    num("w", 220, 4000, int)
    num("h", 120, 4000, int)
    for key in ("title_color", "artist_color", "lyrics_color", "bg_top", "bg_bottom"):
        if not (isinstance(s.get(key), str) and QtGui.QColor(s[key]).isValid()):
            s[key] = DEFAULTS[key]
    if s.get("align") not in ("left", "center"):
        s["align"] = DEFAULTS["align"]
    s["hide_on_change"] = bool(s.get("hide_on_change", True))
    s["skip_assist"] = bool(s.get("skip_assist", True))
    if s.get("source") not in ("auto", "spotify", "audio"):
        s["source"] = "auto"
    s["spotify_client_id"] = str(s.get("spotify_client_id") or "").strip()
    for key in ("x", "y"):
        if s.get(key) is not None:
            try:
                s[key] = int(s[key])
            except Exception:
                s[key] = DEFAULTS[key]
    return s


def save_settings(s):
    try:
        os.makedirs(os.path.dirname(SETTINGS_PATH), exist_ok=True)
        tmp = SETTINGS_PATH + ".tmp"          # write then swap, so a crash can't leave half a file
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(s, f)
        os.replace(tmp, SETTINGS_PATH)
    except Exception:
        pass


# ---------------------------------------------------------------------- UI
LAYOUTS = (("Portrait", (380, 680)), ("Slim", (300, 560)), ("Square", (480, 480)),
           ("Landscape", (760, 300)), ("Banner", (980, 190)))
EDGE = 8


def level_for(rel, nb=0.7):
    """Brightness (0..1) of a line relative to the current one (rel = i - d).
    nb = brightness of the neighbouring lines (the "other lines" setting)."""
    pts = ((-2.0, 0.0), (-1.0, 0.85 * nb), (0.0, 1.0), (1.0, nb), (2.0, 0.7 * nb), (3.0, 0.0))
    if rel <= pts[0][0] or rel >= pts[-1][0]:
        return 0.0
    for (x0, y0), (x1, y1) in zip(pts, pts[1:]):
        if x0 <= rel <= x1:
            return y0 + (y1 - y0) * (rel - x0) / (x1 - x0)
    return 0.0


def clamp01(v):
    return max(0.0, min(1.0, v))


def qcolor(hexstr, alpha=1.0):
    c = QtGui.QColor(hexstr)
    c.setAlphaF(clamp01(alpha))
    return c


class Overlay(QtWidgets.QWidget):
    """Frameless, translucent, always-on-top lyrics window (anti-aliased, display-rate smooth)."""

    def __init__(self, mic=None, demo=False):
        super().__init__()
        self.mic = mic
        self.demo = demo
        self.s = load_settings()
        cfg["interval"] = float(self.s["interval"])
        cfg["hide"] = bool(self.s["hide_on_change"])
        cfg["skip_assist"] = bool(self.s["skip_assist"])
        cfg["source"] = self.s["source"]
        SP.client_id = self.s["spotify_client_id"]

        self.setWindowTitle("LiveLyrics")
        self.setWindowFlags(Qt.FramelessWindowHint | Qt.WindowStaysOnTopHint)
        self.setAttribute(Qt.WA_TranslucentBackground, True)
        self.setMouseTracking(True)
        self.setFocusPolicy(Qt.StrongFocus)
        self.setMinimumSize(220, 120)
        scr = QtWidgets.QApplication.primaryScreen().availableGeometry()
        w, h = int(self.s["w"]), int(self.s["h"])
        x = self.s["x"] if self.s["x"] is not None else scr.right() - w - 40
        self.setGeometry(int(x), int(self.s["y"]), w, h)

        self.d = 0.0
        self.dim = 1.0           # eased brightness factor (1 = normal, lower while unsure)
        self.last_gen = -1
        self.target = 0
        self.cache = {}
        self.times_for = (None, [])
        self.toast = ("", 0.0)
        self.settings_dlg = None
        self._press = None
        self._last_t = time.perf_counter()
        self._last_paint = 0.0

        self.save_timer = QtCore.QTimer(self)
        self.save_timer.setSingleShot(True)
        self.save_timer.setInterval(600)
        self.save_timer.timeout.connect(self.save_geometry)

        self.timer = QtCore.QTimer(self)
        self.timer.setTimerType(Qt.PreciseTimer)
        self.timer.timeout.connect(self.tick)
        self.apply_refresh_rate()
        self.timer.start()

    # ---- display-rate timer
    def apply_refresh_rate(self):
        try:
            rate = float(self.screen().refreshRate())
        except Exception:
            rate = 60.0
        if rate < 24 or rate > 360:
            rate = 60.0
        self.timer.setInterval(max(3, int(round(1000.0 / rate))))

    def showEvent(self, e):
        super().showEvent(e)
        self.apply_refresh_rate()
        wh = self.windowHandle()
        if wh is not None:
            wh.screenChanged.connect(lambda *_: self.apply_refresh_rate())

    # ---- settings helpers
    def apply_setting(self, key, value):
        self.s[key] = value
        if key == "interval":
            cfg["interval"] = float(value)
        elif key == "hide_on_change":
            cfg["hide"] = bool(value)
        elif key == "skip_assist":
            cfg["skip_assist"] = bool(value)
        elif key == "source":
            cfg["source"] = value
            SP.wake.set()
        elif key == "spotify_client_id":
            SP.client_id = str(value).strip()
        elif key == "font":
            self.cache.clear()
        save_settings(self.s)
        self._last_paint = 0.0
        self.update()

    def set_size(self, w, h):
        self.resize(int(w), int(h))

    def rotate(self):
        self.resize(self.height(), self.width())

    def change_font(self, d):
        v = int(max(10, min(60, self.s["font"] + 2 * d)))
        self.apply_setting("font", v)
        self.show_toast(f"Font {v}")

    def nudge(self, secs):
        val = round(max(-5.0, min(5.0, self.s["sync_delay"] + secs)), 1)
        self.apply_setting("sync_delay", val)
        self.show_toast(f"Timing {val:+.1f}s")
        if self.settings_dlg is not None:
            self.settings_dlg.refresh_from_settings()

    def relisten(self):
        if self.mic:
            self.mic.force_check(strong=False)
        self.show_toast("Listening again...")

    def skip_now(self):
        """Manual 'song changed' - hide old lyrics and identify immediately."""
        if spotify_driving():
            SP.wake.set()                    # Spotify knows - just ask it again right now
            self.show_toast("Checking Spotify...")
            return
        if self.mic:
            self.mic.force_check(strong=True, manual=True)
        self.show_toast("Looking for the new song...")

    def show_toast(self, text):
        self.toast = (text, time.time() + 1.6)
        self._last_paint = 0.0

    def save_geometry(self):
        g = self.geometry()
        self.s.update(w=g.width(), h=g.height(), x=g.x(), y=g.y())
        save_settings(self.s)
        self.apply_refresh_rate()

    def moveEvent(self, e):
        super().moveEvent(e)
        self.save_timer.start()

    def resizeEvent(self, e):
        super().resizeEvent(e)
        self.cache.clear()
        self.save_timer.start()

    def open_settings(self):
        if self.settings_dlg is None:
            self.settings_dlg = SettingsDialog(self)
            self.settings_dlg.finished.connect(lambda *_: setattr(self, "settings_dlg", None))
        self.settings_dlg.show()
        self.settings_dlg.raise_()
        self.settings_dlg.activateWindow()

    def quit(self):
        state["running"] = False
        self.save_geometry()
        QtWidgets.QApplication.quit()

    # ---- input
    def keyPressEvent(self, e):
        k = e.key()
        if k == Qt.Key_Escape:
            self.quit()
        elif k == Qt.Key_Up:
            self.nudge(0.5)
        elif k == Qt.Key_Down:
            self.nudge(-0.5)
        elif k in (Qt.Key_Plus, Qt.Key_Equal):
            self.change_font(1)
        elif k == Qt.Key_Minus:
            self.change_font(-1)
        elif k == Qt.Key_R:
            self.relisten()
        elif k == Qt.Key_N:
            self.skip_now()
        elif k == Qt.Key_S:
            self.open_settings()
        else:
            super().keyPressEvent(e)

    def wheelEvent(self, e):
        if e.modifiers() & Qt.ControlModifier:
            self.change_font(1 if e.angleDelta().y() > 0 else -1)

    def edges_at(self, pos):
        x, y, W, H = pos.x(), pos.y(), self.width(), self.height()
        edges = Qt.Edges()
        if x < EDGE:
            edges |= Qt.LeftEdge
        elif x > W - EDGE:
            edges |= Qt.RightEdge
        if y < EDGE:
            edges |= Qt.TopEdge
        elif y > H - EDGE:
            edges |= Qt.BottomEdge
        return edges

    def button_at(self, pos):
        W = self.width()
        if 4 <= pos.y() < 32:
            if pos.x() > W - 34:
                return "close"
            if pos.x() > W - 66:
                return "menu"
        return None

    def mouseMoveEvent(self, e):
        pos = e.position().toPoint()
        if self.button_at(pos):
            self.setCursor(Qt.PointingHandCursor)
            return
        ed = self.edges_at(pos)
        L, R, T, B = (bool(ed & Qt.LeftEdge), bool(ed & Qt.RightEdge),
                      bool(ed & Qt.TopEdge), bool(ed & Qt.BottomEdge))
        if (L and T) or (R and B):
            self.setCursor(Qt.SizeFDiagCursor)
        elif (R and T) or (L and B):
            self.setCursor(Qt.SizeBDiagCursor)
        elif L or R:
            self.setCursor(Qt.SizeHorCursor)
        elif T or B:
            self.setCursor(Qt.SizeVerCursor)
        else:
            self.setCursor(Qt.ArrowCursor)

    def mousePressEvent(self, e):
        if e.button() != Qt.LeftButton:
            return
        pos = e.position().toPoint()
        self._press = self.button_at(pos)
        if self._press:
            return
        wh = self.windowHandle()
        if wh is None:
            return
        ed = self.edges_at(pos)
        if ed:
            wh.startSystemResize(ed)
        else:
            wh.startSystemMove()

    def mouseReleaseEvent(self, e):
        pos = e.position().toPoint()
        pressed, self._press = self._press, None
        if pressed and self.button_at(pos) == pressed:
            if pressed == "close":
                self.quit()
            else:
                self.show_menu(e.globalPosition().toPoint())

    def contextMenuEvent(self, e):
        self.show_menu(e.globalPos())

    def show_menu(self, gpos):
        m = QtWidgets.QMenu(self)
        m.addAction("Settings...", self.open_settings)
        m.addSeparator()
        m.addAction("Quit", self.quit)
        m.exec(gpos)

    # ---- animation / state tick
    def tick(self):
        now = time.perf_counter()
        dt = min(now - self._last_t, 0.1)
        self._last_t = now
        with state_lock:
            s = dict(state)
        need = False
        want = 0.55 if s["hidden"] else 1.0
        if abs(want - self.dim) > 0.003:
            self.dim += (want - self.dim) * (1 - math.exp(-dt * 5.0))     # gentle fade, ~0.4 s
            need = True
        if s["gen"] != self.last_gen:
            self.last_gen = s["gen"]
            self.d = 0.0
            need = True
        lines = s["lyrics"]
        if lines and s["anchor"] is not None and not s["plain"]:
            if self.times_for[0] is not lines:
                self.times_for = (lines, [t for t, _ in lines])
            if s["paused_at"] is not None:
                pos = s["paused_at"] + self.s["sync_delay"]          # Spotify is paused
            else:
                pos = time.time() - s["anchor"] + self.s["sync_delay"]
            target = max(0, bisect_right(self.times_for[1], pos) - 1)
            if target != self.target:
                self.target = target
                need = True
            if abs(target - self.d) > 4:
                self.d = float(target)
                need = True
            elif self.d != target:
                self.d += (target - self.d) * (1 - math.exp(-dt * 11.0))
                if abs(target - self.d) < 0.002:
                    self.d = float(target)
                need = True
        if time.time() < self.toast[1]:
            need = True
        if now - self._last_paint > 0.25:     # slow refresh for dots / status text
            need = True
        if need:
            self._last_paint = now
            self.update()

    # ---- drawing
    def font_for_lyrics(self):
        f = QtGui.QFont("Segoe UI")
        f.setPointSizeF(float(self.s["font"]))
        f.setBold(True)
        f.setStyleStrategy(QtGui.QFont.PreferAntialias)
        return f

    def wrapped_height(self, text, width, font, flags, tag):
        key = (tag, text, int(width), self.s["font"])
        h = self.cache.get(key)
        if h is None:
            fm = QtGui.QFontMetricsF(font)
            h = fm.boundingRect(QRectF(0, 0, width, 100000), flags, text).height()
            self.cache[key] = h
        return h

    def paintEvent(self, ev):
        p = QtGui.QPainter(self)
        p.setRenderHints(QtGui.QPainter.Antialiasing | QtGui.QPainter.TextAntialiasing |
                         QtGui.QPainter.SmoothPixmapTransform)
        W, H = self.width(), self.height()
        s_ = self.s
        with state_lock:
            st = dict(state)

        # ---- background panel (rounded, own opacity)
        R = float(max(0, min(s_["radius"], W / 2, H / 2)))
        path = QtGui.QPainterPath()
        path.addRoundedRect(QRectF(0.5, 0.5, W - 1, H - 1), R, R)
        grad = QtGui.QLinearGradient(0, 0, 0, H)
        grad.setColorAt(0.0, qcolor(s_["bg_top"], s_["bg_alpha"]))
        grad.setColorAt(1.0, qcolor(s_["bg_bottom"], s_["bg_alpha"]))
        p.setCompositionMode(QtGui.QPainter.CompositionMode_Source)
        p.fillPath(path, QtGui.QBrush(grad))
        p.setCompositionMode(QtGui.QPainter.CompositionMode_SourceOver)

        ta = s_["text_alpha"]
        pad = max(18, min(40, int(W * 0.07)))
        center = s_["align"] == "center"
        text_w = W - 2 * pad
        halign = Qt.AlignHCenter if center else Qt.AlignLeft
        wrap_flags = int(halign | Qt.AlignTop | Qt.TextWordWrap)

        # ---- header
        y = 14.0
        if st["title"]:
            tf = QtGui.QFont("Segoe UI")
            tf.setPointSizeF(13.0)
            tf.setWeight(QtGui.QFont.DemiBold)
            tw = text_w - 60
            th = self.wrapped_height(st["title"], tw, tf, wrap_flags, "title")
            p.setFont(tf)
            p.setPen(qcolor(s_["title_color"], ta))
            tx0 = pad + 30 if center else pad     # keep the title centred despite the buttons
            p.drawText(QRectF(tx0, y, tw, th + 2), wrap_flags, st["title"])
            y += th + 1
            af = QtGui.QFont("Segoe UI")
            af.setPointSizeF(10.0)
            ah = self.wrapped_height(st["artist"], text_w, af, wrap_flags, "artist")
            p.setFont(af)
            p.setPen(qcolor(s_["artist_color"], ta))
            p.drawText(QRectF(pad, y, text_w, ah + 2), wrap_flags, st["artist"])
            y += ah
            if st["status"]:
                sf = QtGui.QFont("Segoe UI")
                sf.setPointSizeF(9.0)
                sf.setItalic(True)
                p.setFont(sf)
                p.setPen(qcolor(s_["artist_color"], ta * 0.65))
                p.drawText(QRectF(pad, y + 2, text_w, 20), int(halign | Qt.AlignTop), st["status"])
            y += 18                      # always reserved, so the lyrics never jump
        y += 14
        area_top, area_bot = y, H - 22.0

        # ---- window buttons and resize grip
        p.setOpacity(ta * 0.7)
        bf = QtGui.QFont("Segoe UI Symbol")
        bf.setPointSizeF(11.0)
        p.setFont(bf)
        p.setPen(qcolor(s_["artist_color"]))
        p.drawText(QRectF(W - 34, 4, 28, 26), int(Qt.AlignCenter), "✕")
        p.drawText(QRectF(W - 66, 3, 28, 26), int(Qt.AlignCenter), "⋯")
        p.setPen(QtGui.QPen(qcolor(s_["artist_color"], 0.5), 1.4))
        for k in (6, 11, 16):
            p.drawLine(QPointF(W - k - R * 0.18, H - 6 - R * 0.18),
                       QPointF(W - 6 - R * 0.18, H - k - R * 0.18))
        p.setOpacity(1.0)

        lines = st["lyrics"]
        if not st["title"] or not lines or st["anchor"] is None or st["plain"]:
            if st["plain"] and lines:
                msg = "Synced lyrics aren't available for this song"
            elif st["title"]:
                msg = "" if lines else (st["status"] or "")
            else:
                msg = "♪  Listening" + "." * (int(time.time() * 2) % 4)
            if msg:
                mf = QtGui.QFont("Segoe UI")
                mf.setPointSizeF(14.0)
                mf.setWeight(QtGui.QFont.DemiBold)
                p.setFont(mf)
                p.setOpacity(ta)
                p.setPen(qcolor(s_["title_color"], 0.8))
                p.drawText(QRectF(pad, area_top, text_w, max(area_bot - area_top, 10)),
                           int(Qt.AlignCenter | Qt.TextWordWrap), msg)
                p.setOpacity(1.0)
            self.draw_toast(p, W, H)
            return

        # ---- lyrics
        font = self.font_for_lyrics()
        p.setFont(font)
        gap = float(int(s_["font"] * 0.85))
        d = self.d
        base = int(math.floor(d))
        frac = d - base
        lo, hi = max(0, base - 3), min(len(lines) - 1, base + 5)

        def txt_of(i):
            return lines[i][1] or "♪"

        def h_of(i):
            return self.wrapped_height(txt_of(i), text_w, font, wrap_flags, "ly")

        centers, cur_top = {}, 0.0
        for i in range(lo, hi + 1):
            h = h_of(i)
            centers[i] = cur_top + h / 2
            cur_top += h + gap
        c0 = centers.get(base, 0.0)
        c1 = centers.get(base + 1, c0)
        c_d = c0 * (1 - frac) + c1 * frac

        tgt = min(self.target, len(lines) - 1)
        hc = h_of(tgt)
        pref = area_top + (area_bot - area_top) * (0.30 if H > W else 0.38)
        if tgt > 0:
            need = area_top + 30 + h_of(tgt - 1) + gap + hc / 2
        else:
            need = area_top + hc / 2 + 6
        focus_y = min(max(pref, need), area_bot - hc / 2 - 6)

        FADE = 30.0
        for i in range(lo, hi + 1):
            h = h_of(i)
            yy = focus_y + centers[i] - c_d
            top, bottom = yy - h / 2, yy + h / 2
            lvl = level_for(i - d, s_["other_lines"])
            edge = clamp01(min((top - area_top) / FADE, (area_bot - bottom) / FADE))
            near = max(0.0, 1 - abs(i - d))
            lvl *= edge + (1 - edge) * near
            if lvl <= 0.01:
                continue
            p.setOpacity(ta * lvl * self.dim)   # eased dimming while unsure
            p.setPen(qcolor(s_["lyrics_color"]))
            p.drawText(QRectF(pad, top, text_w, h + 6), wrap_flags, txt_of(i))
        p.setOpacity(1.0)
        self.draw_toast(p, W, H)

    def draw_toast(self, p, W, H):
        text, until = self.toast
        if text and time.time() < until:
            f = QtGui.QFont("Segoe UI")
            f.setPointSizeF(9.0)
            p.setFont(f)
            p.setOpacity(self.s["text_alpha"])
            p.setPen(qcolor("#cfe0ff"))
            p.drawText(QRectF(0, H - 26, W, 20), int(Qt.AlignCenter), text)
            p.setOpacity(1.0)


# --------------------------------------------------------- settings dialog
DIALOG_CSS = """
QDialog, QWidget#content { background: #14192e; }
QScrollArea { border: none; background: #14192e; }
QLabel { color: #e6ecff; font-size: 10pt; }
QLabel#head { color: #4da3ff; font-size: 11pt; font-weight: 600; margin-top: 10px; }
QLabel#hint { color: #8a93aa; font-size: 9pt; }
QLabel#val  { color: #e6ecff; }
QPushButton { background: #2a3358; color: #e6ecff; border: none; border-radius: 6px; padding: 5px 11px; }
QPushButton:hover { background: #36427a; }
QPushButton#primary { background: #4da3ff; color: #08101f; }
QCheckBox, QRadioButton { color: #e6ecff; font-size: 10pt; }
QLineEdit, QComboBox { background: #1d2442; color: #e6ecff; border: 1px solid #2a3358;
                       border-radius: 5px; padding: 4px 6px; }
QComboBox QAbstractItemView { background: #1d2442; color: #e6ecff; selection-background-color: #36427a; }
QSlider::groove:horizontal { height: 6px; background: #2a3358; border-radius: 3px; }
QSlider::sub-page:horizontal { background: #4da3ff; border-radius: 3px; }
QSlider::handle:horizontal { background: #ffffff; width: 14px; margin: -5px 0; border-radius: 7px; }
"""

COLOR_ROWS = (("title_color", "Song title color"), ("artist_color", "Artist / small text color"),
              ("lyrics_color", "Lyrics color"), ("bg_top", "Background color (top)"),
              ("bg_bottom", "Background color (bottom)"))


class SettingsDialog(QtWidgets.QDialog):
    def __init__(self, ov):
        super().__init__(None)
        self.ov = ov
        self.setWindowTitle("LiveLyrics settings")
        self.setWindowFlags(Qt.Window | Qt.WindowStaysOnTopHint)
        self.setStyleSheet(DIALOG_CSS)
        self.resize(470, 700)
        self.sliders = {}
        self.swatches = {}

        outer = QtWidgets.QVBoxLayout(self)
        outer.setContentsMargins(0, 0, 0, 10)
        scroll = QtWidgets.QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        outer.addWidget(scroll, 1)
        content = QtWidgets.QWidget()
        content.setObjectName("content")
        scroll.setWidget(content)
        self.box = QtWidgets.QVBoxLayout(content)
        self.box.setContentsMargins(20, 6, 20, 10)

        S = ov.s
        self.heading("Spotify")
        intro = QtWidgets.QLabel(
            "Link your Spotify account so the lyrics follow what you play exactly: instant "
            "song changes, skips, pauses and seeking, on any of your devices. When Spotify "
            "isn't playing it still listens to the audio around you.")
        intro.setObjectName("hint")
        intro.setWordWrap(True)
        self.box.addWidget(intro)
        steps = QtWidgets.QLabel(
            f"One-time setup:<br>1. Open <a style='color:#4da3ff' href='{DASHBOARD_URL}'>"
            f"Spotify's developer dashboard</a> and create an app (the account that owns it "
            f"needs Spotify Premium).<br>2. Add this Redirect URI, tick <b>Web API</b>, save.<br>"
            f"3. Paste the app's Client ID below and press Connect.")
        steps.setObjectName("hint")
        steps.setTextFormat(Qt.RichText)
        steps.setOpenExternalLinks(True)
        steps.setWordWrap(True)
        self.box.addWidget(steps)
        row = QtWidgets.QHBoxLayout()
        self.redirect_edit = QtWidgets.QLineEdit(SPOTIFY_REDIRECT)
        self.redirect_edit.setReadOnly(True)
        cp = QtWidgets.QPushButton("Copy")
        cp.clicked.connect(lambda: QtWidgets.QApplication.clipboard().setText(SPOTIFY_REDIRECT))
        row.addWidget(self.redirect_edit, 1)
        row.addWidget(cp)
        self.box.addLayout(row)
        self.client_edit = QtWidgets.QLineEdit(S["spotify_client_id"])
        self.client_edit.setPlaceholderText("Spotify Client ID")
        self.client_edit.editingFinished.connect(
            lambda: ov.apply_setting("spotify_client_id", self.client_edit.text().strip()))
        self.box.addWidget(self.client_edit)
        row = QtWidgets.QHBoxLayout()
        self.sp_connect = QtWidgets.QPushButton("Connect Spotify")
        self.sp_connect.setObjectName("primary")
        self.sp_connect.clicked.connect(self.connect_spotify)
        self.sp_disconnect = QtWidgets.QPushButton("Disconnect")
        self.sp_disconnect.clicked.connect(self.disconnect_spotify)
        row.addWidget(self.sp_connect)
        row.addWidget(self.sp_disconnect)
        row.addStretch(1)
        self.box.addLayout(row)
        self.sp_status = QtWidgets.QLabel()
        self.sp_status.setObjectName("hint")
        self.sp_status.setWordWrap(True)
        self.box.addWidget(self.sp_status)
        lab = QtWidgets.QLabel("Where should the song come from?")
        self.box.addWidget(lab)
        self.source_box = QtWidgets.QComboBox()
        for label, val in (("Auto: Spotify when it's playing, otherwise listen", "auto"),
                           ("Spotify only", "spotify"), ("Listen to the audio only", "audio")):
            self.source_box.addItem(label, val)
        self.source_box.setCurrentIndex(max(0, self.source_box.findData(S["source"])))
        self.source_box.currentIndexChanged.connect(
            lambda _=0: ov.apply_setting("source", self.source_box.currentData()))
        self.box.addWidget(self.source_box)
        self.sp_timer = QtCore.QTimer(self)
        self.sp_timer.timeout.connect(self.update_spotify_status)
        self.sp_timer.start(600)
        self.update_spotify_status()

        self.add_slider("interval", "Update speed",
                        "How often it checks while it is still looking for a song. Once a song is "
                        "confirmed it relaxes to every 4 s, and skips, song ends and the N key "
                        "trigger an instant check anyway.",
                        1.0, 10.0, 0.5, lambda v: f"every {v:g} s")
        self.add_slider("sync_delay", "Sync delay",
                        "Shift the lyric timing. Positive = lyrics appear earlier, negative = "
                        "later (same as the Up / Down keys).",
                        -5.0, 5.0, 0.1, lambda v: f"{v:+.1f} s")
        self.add_slider("text_alpha", "Lyrics opacity", "How solid the text is.",
                        0.2, 1.0, 0.01, lambda v: f"{int(round(v * 100))}%")
        self.add_slider("bg_alpha", "Background opacity",
                        "How solid the background panel is (0% = floating text only).",
                        0.0, 1.0, 0.01, lambda v: f"{int(round(v * 100))}%")
        self.add_slider("other_lines", "Other lines brightness",
                        "How bright the lines before and after the current one are "
                        "(the current line is always full brightness).",
                        0.15, 1.0, 0.05, lambda v: f"{int(round(v * 100))}%")
        self.add_slider("font", "Text size", "Size of the lyrics.", 10, 60, 2,
                        lambda v: f"{int(v)}")
        self.add_slider("radius", "Corner roundness", "0 = square corners.", 0, 40, 1,
                        lambda v: f"{int(v)} px")

        self.heading("Colors")
        for key, label in COLOR_ROWS:
            row = QtWidgets.QHBoxLayout()
            row.addWidget(QtWidgets.QLabel(label), 1)
            btn = QtWidgets.QPushButton()
            btn.setFixedWidth(110)
            btn.clicked.connect(lambda _=False, k=key, l=label: self.pick_color(k, l))
            self.swatches[key] = btn
            row.addWidget(btn)
            self.box.addLayout(row)
        self.refresh_swatches()

        self.heading("Layout")
        grid = QtWidgets.QGridLayout()
        for n, (name, (w, h)) in enumerate(LAYOUTS):
            b = QtWidgets.QPushButton(name)
            b.clicked.connect(lambda _=False, w=w, h=h: ov.set_size(w, h))
            grid.addWidget(b, n // 3, n % 3)
        b = QtWidgets.QPushButton("Rotate")
        b.clicked.connect(ov.rotate)
        grid.addWidget(b, 1, 2)
        self.box.addLayout(grid)
        hint = QtWidgets.QLabel("You can also drag any edge of the lyrics window to resize it.")
        hint.setObjectName("hint")
        hint.setWordWrap(True)
        self.box.addWidget(hint)

        self.heading("Alignment")
        arow = QtWidgets.QHBoxLayout()
        self.align_btns = {}
        for label, val in (("Left", "left"), ("Center", "center")):
            rb = QtWidgets.QRadioButton(label)
            rb.setChecked(S["align"] == val)
            rb.toggled.connect(lambda on, v=val: on and ov.apply_setting("align", v))
            self.align_btns[val] = rb
            arow.addWidget(rb)
        arow.addStretch(1)
        self.box.addLayout(arow)

        self.heading("Song changes")
        self.hide_cb = QtWidgets.QCheckBox("Dim lyrics straight away when a skip is suspected")
        self.hide_cb.setChecked(bool(S["hide_on_change"]))
        self.hide_cb.toggled.connect(lambda on: ov.apply_setting("hide_on_change", bool(on)))
        self.box.addWidget(self.hide_cb)
        self.snd_cb = QtWidgets.QCheckBox("Notice skips from sudden sound changes (recommended)")
        self.snd_cb.setChecked(bool(S["skip_assist"]))
        self.snd_cb.toggled.connect(lambda on: ov.apply_setting("skip_assist", bool(on)))
        self.box.addWidget(self.snd_cb)
        hint = QtWidgets.QLabel("Off by default: beats and drops can fool it and make the lyrics "
                                "flicker. Press N any time you skip a song to look for the new "
                                "one right away.")
        hint.setObjectName("hint")
        hint.setWordWrap(True)
        self.box.addWidget(hint)
        self.box.addStretch(1)

        btns = QtWidgets.QHBoxLayout()
        btns.setContentsMargins(20, 0, 20, 0)
        b1 = QtWidgets.QPushButton("Listen again now")
        b1.clicked.connect(ov.relisten)
        b2 = QtWidgets.QPushButton("Reset all")
        b2.clicked.connect(self.reset_all)
        b3 = QtWidgets.QPushButton("Close")
        b3.setObjectName("primary")
        b3.clicked.connect(self.close)
        btns.addWidget(b1)
        btns.addWidget(b2)
        btns.addStretch(1)
        btns.addWidget(b3)
        outer.addLayout(btns)

    # ---- spotify
    def connect_spotify(self):
        cid = self.client_edit.text().strip()
        self.ov.apply_setting("spotify_client_id", cid)
        SP.client_id = cid
        SP.connect()
        self.update_spotify_status()

    def disconnect_spotify(self):
        SP.disconnect()
        self.update_spotify_status()

    def update_spotify_status(self):
        on = SP.connected()
        self.sp_status.setText(SP.status)
        self.sp_connect.setEnabled(not SP.busy)
        self.sp_connect.setText("Reconnect" if on else "Connect Spotify")
        self.sp_disconnect.setEnabled(on)

    # ---- builders
    def heading(self, text):
        lb = QtWidgets.QLabel(text)
        lb.setObjectName("head")
        self.box.addWidget(lb)

    def add_slider(self, key, title, hint, lo, hi, step, fmt):
        self.heading(title)
        h = QtWidgets.QLabel(hint)
        h.setObjectName("hint")
        h.setWordWrap(True)
        self.box.addWidget(h)
        row = QtWidgets.QHBoxLayout()
        sl = QtWidgets.QSlider(Qt.Horizontal)
        sl.setRange(int(round(lo / step)), int(round(hi / step)))
        val = QtWidgets.QLabel()
        val.setObjectName("val")
        val.setMinimumWidth(80)
        val.setAlignment(Qt.AlignRight | Qt.AlignVCenter)
        row.addWidget(sl, 1)
        row.addWidget(val)
        self.box.addLayout(row)
        self.sliders[key] = (sl, step, fmt, val)
        sl.setValue(int(round(self.ov.s[key] / step)))
        val.setText(fmt(self.ov.s[key]))

        def changed(n, key=key, step=step, fmt=fmt, val=val):
            v = round(n * step, 4)
            if key == "font" or key == "radius":
                v = int(v)
            val.setText(fmt(v))
            self.ov.apply_setting(key, v)
        sl.valueChanged.connect(changed)

    def refresh_swatches(self):
        for key, btn in self.swatches.items():
            col = self.ov.s[key]
            lum = QtGui.QColor(col).lightness()
            btn.setStyleSheet(f"background:{col}; color:{'#000' if lum > 140 else '#fff'};")
            btn.setText(col.upper())

    def pick_color(self, key, label):
        c = QtWidgets.QColorDialog.getColor(QtGui.QColor(self.ov.s[key]), self, label)
        if c.isValid():
            self.ov.apply_setting(key, c.name())
            self.refresh_swatches()

    def refresh_from_settings(self):
        for key, (sl, step, fmt, val) in self.sliders.items():
            sl.blockSignals(True)
            sl.setValue(int(round(self.ov.s[key] / step)))
            sl.blockSignals(False)
            val.setText(fmt(self.ov.s[key]))

    def reset_all(self):
        for key, (sl, step, fmt, val) in self.sliders.items():
            sl.setValue(int(round(DEFAULTS[key] / step)))
        for key, _ in COLOR_ROWS:
            self.ov.apply_setting(key, DEFAULTS[key])
        self.refresh_swatches()
        self.align_btns[DEFAULTS["align"]].setChecked(True)
        self.hide_cb.setChecked(bool(DEFAULTS["hide_on_change"]))
        self.snd_cb.setChecked(bool(DEFAULTS["skip_assist"]))

    def closeEvent(self, e):
        self.sp_timer.stop()
        save_settings(self.ov.s)
        super().closeEvent(e)


# -------------------------------------------------------------------- main
def demo_state():
    lines = [(0, ""), (4, "Welcome to the live lyrics demo"), (8, "This line is the one being sung"),
             (12, "Next up comes a second line"), (16, "And then a third line follows after"),
             (20, "A long line that needs to wrap around when the window is narrow like a phone"),
             (26, "Another line here"), (30, "And another one")]
    state.update(title="Demo Song Title", artist="Demo Artist", lyrics=lines,
                 anchor=time.time() - 9, status="", key="demo")


def main():
    demo = "--demo" in sys.argv
    mic = None
    if demo:
        demo_state()
    else:
        if not shutil.which("ffmpeg"):
            state["status"] = "ffmpeg not found - install it and restart"
        try:
            mic = Mic()
            mic.start()
        except Exception as e:
            state["status"] = f"Microphone error: {e}"
        if mic:
            start_listener(mic)
        threading.Thread(target=SP.poll_forever, daemon=True).start()
    app = QtWidgets.QApplication(sys.argv)
    app.setApplicationName("LiveLyrics")
    ov = Overlay(mic, demo)
    ov.show()
    app.aboutToQuit.connect(lambda: (state.__setitem__("running", False), ov.save_geometry()))
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
