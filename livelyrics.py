"""
LiveLyrics - always-on-top live lyrics for music playing around you.

Listens through the default microphone (continuously), identifies the song with
Shazam, fetches synced lyrics from LRCLIB and shows them in a floating,
resizable, Spotify-style window.

Controls
  Drag background ............ move window
  Drag right/bottom edge ..... resize (make it portrait, landscape, anything)
  Right click / ... button ... Settings, Quit
  Up / Down .................. nudge timing +/- 0.5 s for this song only
  + / - (or Ctrl+wheel) ...... font size
  R .......................... re-listen right now
  W .......................... swap to the other song (when "Not it? Try..." is shown)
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
HEDGE_AFTER = 2.5          # no answer after this long: send a second request alongside
SHAZAM_TIMEOUT = 8.0       # give up on one request after this long (the library waits minutes)
MIN_NEW_AUDIO = 2.5        # after a suspected change, wait for this much new audio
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
APP_VERSION = 13   # bumped on every release; the launcher compares this to decide whether to update

DEFAULTS = {"w": 400, "h": 620, "x": None, "y": 60, "font": 20,
            "text_alpha": 1.0,    # lyrics opacity
            "bg_alpha": 0.92,     # background opacity
            "align": "left",
            "radius": 18,         # corner roundness in pixels
            "title_color": "#4da3ff", "artist_color": "#9aa3b8", "lyrics_color": "#ffffff",
            "bg_top": "#1c2f6b", "bg_bottom": "#0a0e1f",
            "dim_on_skip": False,
            "skip_assist": True,   # notice skips from sudden sound changes (never dims the window)
            "source": "auto",     # auto | spotify | audio
            "spotify_client_id": "",
            "other_lines": 0.7,   # brightness of the lines around the current one
            "interval": 2.0,      # seconds between song checks
            "sync_delay": 0.0}    # seconds; + shows lyrics earlier, - later
cfg = {"interval": DEFAULTS["interval"], "hide": False, "skip_assist": True, "source": "auto"}   # read live by the listener thread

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
    "alt": None,           # the other candidate the app was unsure about (can be swapped to)
    "rejected": {},        # song keys the user swapped away from -> ignore until this time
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
    """One LRCLIB request, retried once on a network hiccup (not on a plain 'not found')."""
    for attempt in range(2):
        try:
            r = requests.get("https://lrclib.net/api/" + path, params=params, headers=UA, timeout=8)
            if r.status_code == 200:
                return r.json()
            if r.status_code in (404, 400):
                return None
        except Exception:
            pass
        time.sleep(0.4)
    return None


def _pick(data):
    """Turn an LRCLIB record into (lines, synced, duration)."""
    if not data or not isinstance(data, dict):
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


def _clean_title(t):
    import re
    t = re.sub(r"\s*[\(\[].*?[\)\]]", "", t or "")                    # (feat. X) (Remastered) [Live]
    t = re.sub(r"\s+-\s+.*$", "", t)                                  # "Song - Remastered 2011"
    t = re.sub(r"\s+(feat\.?|ft\.?|featuring)\s+.*$", "", t, flags=re.I)
    return t.strip() or (t or "")


def _first_artist(a):
    import re
    first = re.split(r"\s*(?:&|,|;|/|\bfeat\.?|\bft\.?|\bfeaturing\b|\bwith\b|\bx\b)\s*", a or "",
                     maxsplit=1, flags=re.I)[0].strip()
    return first or (a or "")


def _best(records, duration):
    """Best usable record: synced beats plain; among equals the one closest in length to the song."""
    cands = []
    for rec in records:
        got = _pick(rec)
        if not got:
            continue
        rec_dur = got[2]
        gap = abs(rec_dur - duration) if (duration and rec_dur) else 999.0
        cands.append((0 if got[1] else 1, gap, got))
    cands.sort(key=lambda c: (c[0], c[1]))
    return cands[0][2] if cands else None


def _lookup(title, artist, album=None, duration=None):
    """Exact lookup and fuzzy search in parallel for one title/artist spelling."""
    exact_params = {"track_name": title, "artist_name": artist}
    if album:
        exact_params["album_name"] = album
    if duration:
        exact_params["duration"] = int(round(duration))
    out = {}

    def run(name, path, prm):
        out[name] = _lrclib(path, prm)
    threads = [threading.Thread(target=run, args=("get", "get", exact_params)),
               threading.Thread(target=run, args=("search", "search",
                                                  {"track_name": title, "artist_name": artist}))]
    for t in threads:
        t.start()
    for t in threads:
        t.join(20)
    records = []
    if isinstance(out.get("get"), dict):
        records.append(out["get"])
    if isinstance(out.get("search"), list):
        records.extend(r for r in out["search"] if isinstance(r, dict))
    return _best(records, duration)


def _free_search(title, artist, duration=None):
    """Last resort: free-text search, accepting only results whose title looks right."""
    res = _lrclib("search", {"q": f"{title} {artist}"})
    if not isinstance(res, list):
        return None
    want = norm_name(title)
    ok = [r for r in res if want and (want in norm_name(r.get("trackName", ""))
                                      or norm_name(r.get("trackName", "")) in want)]
    return _best(ok, duration)


def _itunes_duration(title, artist):
    """Song length from Apple's public search, used when LRCLIB has no length."""
    try:
        r = requests.get("https://itunes.apple.com/search", timeout=6, headers=UA,
                         params={"term": f"{title} {artist}", "entity": "song", "limit": 8})
        want_t, want_a = norm_name(_clean_title(title)), norm_name(_first_artist(artist))
        for rec in (r.json().get("results") or []):
            if (norm_name(_clean_title(rec.get("trackName", ""))) == want_t
                    and want_a and want_a in norm_name(rec.get("artistName", ""))
                    and rec.get("trackTimeMillis")):
                return rec["trackTimeMillis"] / 1000.0
    except Exception:
        pass
    return None


def _estimate_times(lines, duration):
    """Only plain text exists: spread the lines over the song so they still move along with it.
    Rough (the user can nudge it with Up/Down), but far better than a static wall of text."""
    texts = [l[1].strip() for l in lines]
    while texts and not texts[-1]:
        texts.pop()
    while texts and not texts[0]:
        texts.pop(0)
    weights = [1.0 if t else 0.7 for t in texts]
    if not texts or not duration or duration < 30:
        return None
    start, end = min(14.0, duration * 0.07), duration * 0.92
    total, acc, out = sum(weights), 0.0, []
    for t, w in zip(texts, weights):
        out.append((start + (end - start) * acc / total, t))
        acc += w
    return out


def fetch_lyrics(title, artist, album=None, duration=None):
    """Return (lines, synced, duration_seconds_or_None); synced is True, False (plain text only)
    or "est" (plain text with estimated timing).
    Tries Shazam's exact spelling first, then cleaned-up title / first artist, then free search,
    and keeps going until it finds SYNCED lyrics (plain text is the fallback)."""
    tries, seen = [(title, artist, album, duration)], {(title, artist)}
    ct, fa = _clean_title(title), _first_artist(artist)
    for t_, a_ in ((ct, artist), (title, fa), (ct, fa)):
        if (t_, a_) not in seen:
            seen.add((t_, a_))
            tries.append((t_, a_, None, None))
    found = None
    for t_, a_, al_, d_ in tries:
        got = _lookup(t_, a_, al_, d_ or duration)
        if got and (got[1] or found is None):
            found = got
        if found and found[1]:
            break
    if not (found and found[1]):
        got = _free_search(ct, fa, duration)
        if got and (got[1] or found is None):
            found = got
    if not found:
        log(f"no lyrics found for {title!r} - {artist!r} (tried {len(tries)} spellings + free search)")
        return [], False, duration or _itunes_duration(title, artist)
    lines, synced, dur = found
    if not dur:
        dur = duration or _itunes_duration(title, artist)
    if not synced:
        est = _estimate_times(lines, dur or duration)
        log(f"only plain lyrics for {title!r}" + (" - using estimated timing" if est else ""))
        if est:
            return est, "est", dur
    return lines, synced, dur


def lyric_status(lines, synced):
    if not lines:
        return "No lyrics found"
    if synced == "est":
        return "Timing estimated - no synced lyrics found"
    return ""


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
        self.sens = 1.0              # grows after false alarms (music with heavy beats), eases back after real changes
        self.watch = False           # True around the expected end of the song: be more sensitive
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
            if fast > FAST_CHANGE_THRESHOLD * self.sens * (0.6 if self.watch else 1.0):
                self.pending = (now - 0.6, False, False)
                self.cool_until = now + 15.0 * self.sens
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
            gap = best >= (2 if self.watch else 3) and recovered
            gap_end_t = best_end

        if gap:
            self.pending = (gap_end_t - 0.3, False, False)
            self.cool_until = now + 15.0
            log(f"sound trigger (silence gap, dist {dist:.2f})")
        elif cfg["skip_assist"] and dist > SPEC_CHANGE_THRESHOLD * self.sens * (0.6 if self.watch else 1.0):
            self.pending = (now - 1.5, False, False)
            self.cool_until = now + 15.0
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
net = {"fails": 0}            # consecutive failed Shazam requests (shared with the listener)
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


async def _recognize_hedged(shazam, wav):
    """Ask Shazam; if it is slow, race a second request on a fresh connection and take the first
    good answer. A stalled connection then costs ~2.5 s instead of the full timeout."""
    tasks = {asyncio.ensure_future(shazam.recognize(wav))}
    started = time.time()
    hedged = False
    last_exc = None
    while tasks:
        left = SHAZAM_TIMEOUT - (time.time() - started)
        wait = min(HEDGE_AFTER - (time.time() - started), left) if not hedged else left
        if wait <= 0 and hedged:
            break
        done, _ = await asyncio.wait(tasks, timeout=max(wait, 0.05),
                                     return_when=asyncio.FIRST_COMPLETED)
        if not done:
            if not hedged and net["fails"] < 2:
                hedged = True
                try:
                    from shazamio import Shazam as _Fresh
                    tasks.add(asyncio.ensure_future(_Fresh().recognize(wav)))
                    log_throttled("sz_hedge", "Shazam slow - sent a second request", 10)
                except Exception:
                    pass
                continue
            break
        for t in done:
            tasks.discard(t)
            if t.exception() is None:
                for o in tasks:
                    o.cancel()
                return t.result()
            last_exc = t.exception()
    for o in tasks:
        o.cancel()
    if last_exc is not None:
        raise last_exc
    raise asyncio.TimeoutError()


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
    t_req = time.time()
    try:
        res = await _recognize_hedged(shazam, wav)
    except asyncio.TimeoutError:
        last_error["msg"] = f"Shazam did not answer within {SHAZAM_TIMEOUT:.0f}s"
        log_throttled("sz_slow", last_error["msg"], 5)
        return None
    except Exception as e:
        last_error["msg"] = f"{type(e).__name__}: {e}"
        return None
    took = time.time() - t_req
    log_throttled("sz_lat", f"Shazam answered in {took:.1f}s ({len(audio) / sr:.1f}s of audio sent)", 20)
    last_error["msg"] = None
    if not isinstance(res, dict):
        return None
    track, matches = res.get("track"), res.get("matches") or []
    if not track or not matches:
        return None
    return (track.get("key"), track.get("title", ""), track.get("subtitle", ""),
            float(matches[0].get("offset", 0.0)))


ALT_SHOW_SECONDS = 150.0
REJECT_SECONDS = 150.0


def _refetch(key, title, artist):
    lines, synced, dur = fetch_lyrics(title, artist)
    with state_lock:
        if state["key"] == key:
            state["lyrics"], state["plain"] = lines, not synced
            state["status"] = lyric_status(lines, synced)
            if dur and not state["duration"]:
                state["duration"] = dur


def swap_song():
    """Switch to the other candidate. Pressing again switches back. The song swapped away from is
    ignored for a while so the next 'feel good' chorus doesn't flip it right back."""
    with state_lock:
        alt = state["alt"]
        if not alt or time.time() - alt["t"] > ALT_SHOW_SECONDS:
            return None
        cur = dict(key=state["key"], title=state["title"], artist=state["artist"],
                   lyrics=state["lyrics"], plain=state["plain"], anchor=state["anchor"],
                   duration=state["duration"], t=time.time())
        rej = {k: v for k, v in state["rejected"].items() if v > time.time()}
        rej.pop(alt["key"], None)
        if cur["key"]:
            rej[cur["key"]] = time.time() + REJECT_SECONDS
        state.update(title=alt["title"], artist=alt["artist"], lyrics=alt["lyrics"],
                     plain=alt["plain"], anchor=alt["anchor"], key=alt["key"],
                     duration=alt["duration"], manual_offset=0.0, hidden=False,
                     status="" if alt["lyrics"] else "Finding lyrics...", paused_at=None,
                     alt=cur if cur["key"] else None, rejected=rej, gen=state["gen"] + 1)
        need_lyrics = not alt["lyrics"]
    log(f"swapped to {alt['title']!r} - {alt['artist']!r}")
    if need_lyrics:
        threading.Thread(target=_refetch, args=(alt["key"], alt["title"], alt["artist"]),
                         daemon=True).start()
    return alt["title"]


def clear_song(status="Listening..."):
    with state_lock:
        state.update(status=status, title="", artist="", lyrics=[], anchor=None,
                     key=None, hidden=False, duration=None, paused_at=None, alt=None,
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
STABLE_INTERVAL = 8.0     # routine check interval once a song is confirmed (skips, ends and
                          # the N key trigger instant checks anyway; this also spares Shazam)
BACKOFF = [0.5, 1.0, 4.0, 8.0, 15.0, 30.0, 45.0, 60.0, 90.0, 120.0]   # seconds to wait after the Nth failure in a row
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
    anchors = deque(maxlen=7)   # recent anchor estimates for the current song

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
                end_t = anchor + lines_[-1][0] + 14.0     # no length known: last lyric + outro
        near_end = end_t is not None and now >= end_t - END_LEAD
        ended = end_t is not None and now >= end_t + 1.0
        watching = end_t is not None and end_t - 15.0 <= now <= end_t + 30.0
        mic.watch = watching
        if near_end and ended_gen != gen_:
            ended_gen = gen_
            t_cut = max(end_t + 0.2, now - 12.0)          # only audio after the end counts
            cut_tries, last_try, end_same = 0, 0.0, 0
            cand_key, cand_n = None, 0
            log(f"song timer fired for {state['title']!r} (duration {dur})")
            with state_lock:
                state["status"] = END_MSG        # (the lyrics are only dimmed once the song is really over)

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
                    state["hidden"] = bool(cfg["hide"])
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
            if confirm >= 2 and state["key"] is not None and not near_end and not watching:
                gap = max(cfg["interval"], STABLE_INTERVAL)
            elif near_end:
                gap = 1.0
            elif watching:
                gap = min(cfg["interval"], 2.0)       # the song is about to end: look more often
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
            net["fails"] = fails
            if fails in (1, 5, 20) or fails % 50 == 0:
                log(f"Shazam error #{fails}: {last_error['msg']}")
            wait = BACKOFF[min(fails - 1, len(BACKOFF) - 1)]
            if wait >= 8:
                log_throttled("sz_pause", f"Shazam not responding ({fails} failures in a row) - pausing {wait:.0f}s "
                              "so it can recover", 20)
            with state_lock:
                if not state["title"]:
                    state["status"] = (f"Shazam isn't responding - pausing {wait:.0f}s, "
                                       "or link Spotify in Settings" if wait >= 8 else NET_MSG)
            waited = 0.0
            while waited < wait and state["running"]:        # pressing N / R ends the pause early
                await asyncio.sleep(0.5)
                waited += 0.5
                if mic.pending and mic.pending[2]:
                    break
            mic.pending = mic.pending if (mic.pending and mic.pending[2]) else None   # drop stale sound triggers
            t_cut = None if not manual else t_cut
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
            net["fails"] = 0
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
            rejected_until = state["rejected"].get(key, 0.0)
            cur_snap = dict(key=cur_key, title=cur_title, artist=cur_artist, lyrics=state["lyrics"],
                            plain=state["plain"], anchor=old_anchor, duration=state["duration"],
                            t=time.time())
        if rejected_until > time.time() and cur_key is not None and key != cur_key:
            last_ok = time.time()                  # the user said "not this one": keep what they chose
            misses, cand_key, cand_n = 0, None, 0
            continue
        same = cur_key is not None and (
            cur_key == key or
            (norm_name(title) == norm_name(cur_title) and
             norm_name(artist) == norm_name(cur_artist)))

        if same:
            if t_cut is not None and not manual and not ended:
                mic.sens = min(2.5, mic.sens * 1.3)          # false alarm: the song never changed
                log_throttled("sens", f"sound trigger was a false alarm - detector sensitivity now x{1 / mic.sens:.2f}", 5)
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
                if old_anchor is not None and last_info["secs"] < 4.0:
                    pass                                     # too short to trust for timing
                elif old_anchor is None:
                    anchors.clear()
                    anchors.append(new_anchor)
                    state["anchor"] = new_anchor
                else:
                    med = float(np.median(anchors)) if anchors else old_anchor
                    if abs(new_anchor - med) > 2.5 and anchors and abs(new_anchor - anchors[-1]) < 1.2:
                        anchors.clear()              # two estimates agree on a new position: a seek / restart
                        anchors.append(new_anchor)
                        state["anchor"] = new_anchor
                    elif abs(new_anchor - med) <= 2.5:
                        anchors.append(new_anchor)
                        state["anchor"] = float(np.median(anchors))
                    else:
                        anchors.append(new_anchor)   # lone outlier: remember it, don't move the lyrics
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

        # a flip on a routine check (not a skip, not the song ending) is where Shazam may have picked
        # the wrong one of two similar songs: keep the old one around so the user can swap back
        flip = cur_key is not None and not (near_end or manual or t_cut is not None)
        confirm = 0
        t_cut = None
        manual = False
        end_same = 0
        cand_key, cand_n = None, 0
        last_ok = time.time()
        mic.sens = max(1.0, mic.sens * 0.9)
        anchors.clear()
        anchors.append(new_anchor)
        log(f"now playing: {title!r} - {artist!r}" + (f" ({time.time() - end_t:+.1f}s vs expected end of previous song)" if end_t else ""))
        with state_lock:
            state.update(status="Finding lyrics...", title=title, artist=artist,
                         lyrics=[], anchor=new_anchor, key=key, hidden=False,
                         manual_offset=0.0, duration=None, paused_at=None,
                         alt=cur_snap if flip else None, gen=state["gen"] + 1)
            if manual:
                state["rejected"] = {}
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
                state["status"] = lyric_status(lines, synced)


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
                             duration=dur, paused_at=None if playing else progress, alt=None,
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
                state["status"] = lyric_status(lines, synced)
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
    s["dim_on_skip"] = bool(s.get("dim_on_skip", False))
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
        cfg["hide"] = bool(self.s["dim_on_skip"])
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
        self._swap_rect = None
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
        elif key == "dim_on_skip":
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
        """Up/Down keys: a quick fix for THIS song only. It resets by itself on the next song and
        never touches the saved Sync delay slider in Settings."""
        with state_lock:
            val = round(max(-8.0, min(8.0, state["manual_offset"] + secs)), 1)
            state["manual_offset"] = val
        self.show_toast(f"This song {val:+.1f}s")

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

    def do_swap(self):
        name = swap_song()
        if name:
            self.show_toast(f"Switched to {name}")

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
        elif k == Qt.Key_W:
            self.do_swap()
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
        r = self._swap_rect
        if r is not None and r.contains(QPointF(pos)):
            return "swap"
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
            elif pressed == "swap":
                self.do_swap()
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
                pos = s["paused_at"] + self.s["sync_delay"] + s["manual_offset"]   # Spotify is paused
            else:
                pos = time.time() - s["anchor"] + self.s["sync_delay"] + s["manual_offset"]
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
        self._swap_rect = None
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
            self._swap_rect = None
            alt = st.get("alt")
            if alt and not st["status"] and time.time() - alt["t"] < ALT_SHOW_SECONDS:
                pf = QtGui.QFont("Segoe UI")
                pf.setPointSizeF(8.5)
                fm = QtGui.QFontMetrics(pf)
                label = fm.elidedText("\u21C4  Not it? Try: " + alt["title"], Qt.ElideRight, int(text_w - 22))
                pw = fm.horizontalAdvance(label) + 22
                px = (W - pw) / 2 if center else pad
                self._swap_rect = QRectF(px, y + 1, pw, 20)
                pp = QtGui.QPainterPath()
                pp.addRoundedRect(self._swap_rect, 10, 10)
                p.setOpacity(ta)
                p.fillPath(pp, QtGui.QColor(255, 255, 255, 38))
                p.setFont(pf)
                p.setPen(qcolor(s_["title_color"]))
                p.drawText(self._swap_rect, int(Qt.AlignCenter), label)
                p.setOpacity(1.0)
            y += 24                      # always reserved, so the lyrics never jump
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

THEMES = (   # name: title, artist/small text, lyrics, background top, background bottom
    ("Midnight",        "#4da3ff", "#9aa3b8", "#ffffff", "#1c2f6b", "#0a0e1f"),
    ("Sunset",          "#ffb347", "#e8b4a0", "#fff4ec", "#b5446e", "#2a1233"),
    ("Emerald Night",   "#3ddc97", "#8fb5a3", "#f2fff8", "#0f4a3c", "#07140f"),
    ("Ocean",           "#5ce1e6", "#8fb8c9", "#ffffff", "#0b4f6c", "#061a24"),
    ("Rose Quartz",     "#ff7eb6", "#d9a3bd", "#fff0f6", "#6b2a4e", "#1d0d18"),
    ("Amber Glow",      "#ffc857", "#c9b58a", "#fff8e6", "#5a3a12", "#140d05"),
    ("Lavender Haze",   "#c4a7ff", "#a79bc9", "#faf7ff", "#3d2f7a", "#130f26"),
    ("Neon Tokyo",      "#00f5d4", "#f15bb5", "#ffffff", "#2d0a4e", "#0a0220"),
    ("Crimson",         "#ff5c5c", "#c99a9a", "#fff1f1", "#6b1420", "#190509"),
    ("Graphite",        "#ffffff", "#9a9a9a", "#f0f0f0", "#2b2b2b", "#0d0d0d"),
    ("Paper (light)",   "#1b5fd1", "#6b7280", "#1f2430", "#f4f1ea", "#dcd6c8"),
)

COLOR_ROWS = (("title_color", "Song title color"), ("artist_color", "Artist / small text color"),
              ("lyrics_color", "Lyrics color"), ("bg_top", "Background color (top)"),
              ("bg_bottom", "Background color (bottom)"))


class WheelGuard(QtCore.QObject):
    """Stops dropdowns and sliders reacting to the mouse wheel while you scroll the page past them."""

    def __init__(self, scroll):
        super().__init__(scroll)
        self.scroll = scroll

    def eventFilter(self, obj, ev):
        if ev.type() == QtCore.QEvent.Wheel and not obj.hasFocus():
            sb = self.scroll.verticalScrollBar()
            sb.setValue(sb.value() - int(ev.angleDelta().y() / 120 * 60))
            return True
        return False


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

        self.heading("Color themes")
        grid = QtWidgets.QGridLayout()
        for n, (name, tc, ac, lc, top, bot) in enumerate(THEMES):
            b = QtWidgets.QPushButton(name)
            b.setCursor(Qt.PointingHandCursor)
            b.setMinimumHeight(34)
            b.setStyleSheet(f"QPushButton {{ background: qlineargradient(x1:0,y1:0,x2:0,y2:1, "
                            f"stop:0 {top}, stop:1 {bot}); color: {tc}; border: 1px solid #3a4470; "
                            f"border-radius: 8px; font-weight: 600; }} "
                            f"QPushButton:hover {{ border: 1px solid #ffffff; }}")
            b.clicked.connect(lambda _=False, t=(tc, ac, lc, top, bot): self.apply_theme(t))
            grid.addWidget(b, n // 3, n % 3)
        self.box.addLayout(grid)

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
        self.hide_cb = QtWidgets.QCheckBox("Dim the lyrics when I press N (off = lyrics never change shade)")
        self.hide_cb.setChecked(bool(S["dim_on_skip"]))
        self.hide_cb.toggled.connect(lambda on: ov.apply_setting("dim_on_skip", bool(on)))
        self.box.addWidget(self.hide_cb)
        self.snd_cb = QtWidgets.QCheckBox("Notice skips from sudden sound changes (recommended)")
        self.snd_cb.setChecked(bool(S["skip_assist"]))
        self.snd_cb.toggled.connect(lambda on: ov.apply_setting("skip_assist", bool(on)))
        self.box.addWidget(self.snd_cb)
        hint = QtWidgets.QLabel("On by default. It makes the app re-check when the sound changes "
                                "suddenly, and it calms itself down if heavy beats fool it. Press "
                                "N any time you skip a song to look for the new one right away.")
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

        self.guard = WheelGuard(scroll)               # scrolling the page must not change a dropdown/slider
        for w in (content.findChildren(QtWidgets.QComboBox) + content.findChildren(QtWidgets.QAbstractSlider)):
            w.setFocusPolicy(Qt.StrongFocus)
            w.installEventFilter(self.guard)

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

    def apply_theme(self, t):
        for (key, _), val in zip(COLOR_ROWS, t):
            self.ov.apply_setting(key, val)
        self.refresh_swatches()

    def pick_color(self, key, label):
        old = self.ov.s[key]
        dlg = QtWidgets.QColorDialog(QtGui.QColor(old), self)
        dlg.setWindowTitle(label)
        dlg.setWindowFlag(Qt.WindowStaysOnTopHint, True)

        def live(c):                                   # every drag in the picker shows up right away
            if c.isValid():
                self.ov.apply_setting(key, c.name())
                self.refresh_swatches()
        dlg.currentColorChanged.connect(live)
        if dlg.exec() != QtWidgets.QDialog.Accepted:   # Cancel: put the old color back
            self.ov.apply_setting(key, old)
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
        self.hide_cb.setChecked(bool(DEFAULTS["dim_on_skip"]))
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


APP_ICON_B64 = (
    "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"
)


def app_icon():
    pm = QtGui.QPixmap()
    pm.loadFromData(base64.b64decode(APP_ICON_B64), "PNG")
    return QtGui.QIcon(pm)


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
    if sys.platform == "win32":       # own taskbar identity, so Windows shows OUR icon, not Python's
        try:
            import ctypes
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("LiveLyrics.App")
        except Exception:
            pass
    app = QtWidgets.QApplication(sys.argv)
    app.setApplicationName("LiveLyrics")
    app.setWindowIcon(app_icon())
    ov = Overlay(mic, demo)
    ov.show()
    app.aboutToQuit.connect(lambda: (state.__setitem__("running", False), ov.save_geometry()))
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
