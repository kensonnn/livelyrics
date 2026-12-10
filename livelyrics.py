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
APP_VERSION = 11   # bumped on every release; the launcher compares this to decide whether to update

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

        if ended and not manual:
            with state_lock:
                if state["key"] is not None and not state["hidden"] and state["status"] == END_MSG:
                    state["hidden"] = True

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
        self.hide_cb = QtWidgets.QCheckBox("Dim lyrics straight away when a skip is suspected")
        self.hide_cb.setChecked(bool(S["hide_on_change"]))
        self.hide_cb.toggled.connect(lambda on: ov.apply_setting("hide_on_change", bool(on)))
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


APP_ICON_B64 = (
    "iVBORw0KGgoAAAANSUhEUgAAAIAAAACACAYAAADDPmHLAAArRUlEQVR42u19e5RlVXnn79vn3Efdqq7uquoHDahAgwiCNIIEY7BR"
    "kxEIOKyJRULEWdGMK8bXUjOa0ZllQ+KbjLiM0TCuJI5LDdKjQyCDGh+kHZwogoBIE950g/S7Xl1Vt+69Z3/f/HFee++zz61bVV1F"
    "d4diFXX73nvuOff89v7e3+8jLPFndFQCANi2jXT63Hl/OvtC0XIea76QRJ8tIpuIMCSs1wECQCACpI8BACLxL+K/8bMCSZ9D+jry"
    "46X4fPxvIP0E8xyUnFPS86Wvi+dYgvG8ca7safN4+7PE+Cw4j8V6Hp7vJQDRfjDGBfK4InqAiX5S0cE9O7ZdtCu/8TcHAIBtV+ml"
    "4EeLPnKrKFwLAcW39dz3TZyqVP0yze03EHAeqcoaUiFENER3AIkg3OkB+PQmOTdezAUBAOy5yfnCKd58C77seeoKnPkX9nUZn9sL"
    "8P6F5wCfPCZSABRIBQAIwhGE2xMiuEchuDVC+/bHt13yWPJ+wlYQriNeoQUgNDoKle74c99/6HVE4dtEoiuD6kBNdASOZiG6IwIw"
    "CRMgJNn5FgC8uetEEtDTm8glN7e4s3M8zUVVXBJkAibm62J+f8+Ox9J2vPu8iCSvCQgCYQUKSQVVkArB7emWEN1CHH3pkW9e9oNM"
    "Imwb5VTOLc8CGL05SEXOee+buYAV/Rmp4PWkKtCtKQjrCCREApWCbYnw+YAX80ZIiQqw39dd3MKzo+FRE8aioO6LpXzHY+nAlx4v"
    "8aIQsICFSIUq7Eskg/4udOcjj95yxV0uRod1AWzZeke4/brXRBe8+5HBqHr8RyHqnRRWVTQ3yYAIxXKLUpAOD/DsfS0DXnoA37fj"
    "SxYEPPudPGJbCgvFUTMFSbQU4H22jYiwMAGkKn1KdIcF+q8wO/HfHvvOm6ewZWuI7ddFh20BpOCf896Dr1JB398Elb7To+a4CJgJ"
    "FJi62gt8BvR8wHMi/cQLunUDfQuiVMc6wIoffFt2OpK07HMJxoJEqao4PMB7jmfRIFGquoq403yYo9YfPnHbG3+8ZcvWcHsPi4Dm"
    "1fc3Q227ivQ57514pwpqnyVCqNszERGFNvDIQLRumHC2awRcouPnAb5gI7iLAh5PASX/LoJsC4Qi8OaOJ+ezpbBgHGmyXMCLWIap"
    "iEQqrIUQjkR33vv4rb/zV6OjNwfbtl3FxS/V0wLIwd/83rFPB7WhD+i5cRHWQkop780vrs5MT4qwB/jkea+e50Ttuc+7x8N/7oIr"
    "WLIIJJPzReytB7mNQJawKbqb+XUtN/DO8cIMIlKVBkXt6eufvO2qD863CMoWAG3ZKsH26yja/J6x/x42ht7fmR2LCBwARPaNT1wy"
    "V0+6KqEX4IWzY/Ldzl7JUNxZYu9YVyWI7/uLf9MXHpHjFTg3zxT1KHcTlw1463gWAXRYXRXquanPPPF/fu9Ptmy5I9y+/TXatwjI"
    "r/MljME/8OmwMfKBTnOsQ8IhAPL68YbYF0ds56szEfXJ7nYXRL7jPYCniyk91rUt0EXvS5l4tiWASImUFMt5LRxP7o6nshjE8gEv"
    "xedFgCisDlSi5sT1T377mg8mi6BgEwR+g+/kaPN79r4j7Fv7sc7ceIeEQzEsfL8Rlop9Th6xZegVgWdDWjgLw1gUsX3AiSTg7HkC"
    "gyDJijQ+D/bnE9j4rOLrprTy/YpHeqHwfgMsZ8FJiQpYJuAz9U0iinU7UtWBi9accun++75/5U+xZWuIndu5VAKMjkqwbRvps9+9"
    "58KwMnCn6DaEOyoV+0VrmA1fW4qegHVzHfBd4B39n32OpEB2sfx9Xoc3ZAtPAMdV9mSrffLZC0WNQo69IOSAshLAizjxDxZAMVEA"
    "rZu/sfM7b/mJGycg0+jDVtCZ+/c1qpXwPlLVTdyZYZBSfj3rGF6ZtW9cpLFj4SwE767PgM+fI8+OM31t8izMslh/HuQTeMx/r4Zw"
    "taSYBoAdEHBiSOJaiysIvGWIM4VVxbrz+MxAbfP+Mx+cxXXXZhen8t0PheuIw0A+EdRWb9KdmQhEKgbIFpde4IznhXPxnR0vDIiG"
    "MINFxyCz85owhHUu4rNz279k/JqqwhT7ZKkFz/HZ9aX2R6JqpHjN8bVpWxVx+lhnx7N5vRJ7QeaiFng2hHHvxJGQmd0kZmDM9YjY"
    "cJG56C2RKI6akar0bWpMHfoErruOMbpNWcs7cRX02e/c9/KgUrlbdIchrAChgmVtieF8l4sp8gtiP9/t9hdxdzx7d7xPxJMj+iW3"
    "UD2SClYAydylVvjdY+gVwgZEReMwlQRJUIgsiSKGmym5nFiuHe8/XiBgUoHSHJ2/67tv/XmqCkIA2HbmaCIO+HqlqhR1miAiKgJf"
    "dPnECuaYXgEbCyJd5WysUrYCQATuDnwq7gmZ2BdD9JLPDzdEMBEKaWPTqXOt+aKoT91B4yg2NIShDgoOxUqI+u7HE4RBVCMlresB"
    "vA5nPhhfcWb4vePZV4e1ge3cmdEQCaRUT3l0vGvwWfrdBN+07A0DTxwr3szhFx7be5OoaM0J3DAzjLiEHboVEcsoFBF/2EDyZegP"
    "pySfQfnrZO74wrVhJYB3U+mawlqAaHbLU997+48wenMQppeiIO8hCkSYBVQW+2ZP5I2tBSEl1n6qO10VkAPMXuDJvO3k7thEJGeL"
    "gOz3poAkYlm8Tr7fKidnN6dnJSdVJNItzwB7x1vnpJUDPj+vEEhY8B4AP8ru4zl/tPskVOhhEa4kgRbyJzPKonri0e2chILN3Z6r"
    "BjIXCKUqIC2IMIAne6ORtRhMCS2FyJxYhmsehhYzv8B25DGXELYHRxTbfVHElnegFIHci+weU/ZkJZcZ+Pz4VAB1qMOn79z+x0/F"
    "0b2A3xDUhqrR7MGICGGh9Aqe1GwW2YMNsKPzRdhxB1NDL1ETlLt6SXFRtsvS+2r+peTGZ/ecHEdNHL2cCgiRXIUbwUuo1FQwLDoh"
    "sAiYBZFmaC1otTX6aiFGVleTexKfpNnSaLW1sQioWGSSqOHUNRRvfGAZgc9deBKRSFX6qyzTbwDwl2H8sr4Sup0YC+iS5HHDvLAs"
    "+Nzid40+NiJvCfAw9b8YhpwBavKXKAUf2f/IkAC2zE9vu+S1MUKZSsl2OguYY3A7mhFFjE5HI9KxO6eIUA0VGvUQI2traNRDXHnx"
    "Sbj6kk1gju9PEBCuvfHn+Nrtj2NosAatzQCQKwxc4N1ilGUF3gisCYEjCPOVAD4XnvNHu05gwfncmQGBlQiVRNZcQ8/1PQ1R7+z4"
    "gmqAGcQRww7IdXi620ml+KagU7Yg4qfJWSxG0EUEmhlaM9qRoBNpaB3/myAIFdBXUxgarGNoVRXHjfRh40gfjl/bwAuO68dxIw2s"
    "G6pjZHUNfbXQmyqoVVQc10i/vxFXi9WbYaJknoM4qmoFgM/tAMV6DgQ+/8TXfvGEUIgvVGHfKu40ORaI7MmisaFD2QoF5xa/WAEU"
    "sV43gjbuzicxxHvi5hGgki1PCfCKCKQo/ps8n1r3mgGtE3HNsegGBKEiVCuEwYEqhldVMLK6ig1DNZywtg8nrOvDccN1bBiOAR5o"
    "VLpXRiSGYqqCtBYEAYHNYBYkAZi6hJvdHY+VAT4/nsCaoSqrlG5dGDLogoACCFjIVJJmEsc1/MyonxXRYlsFJDueTDVBhgFo6naK"
    "by4ZoCMBnQBEAug2g5MAGxCL4GqoMNAIsbo/xMhgFRuHazhuuIaNI3Ucv7aO9UM1jAxWsXqggkB1r39JRbsgVzmW1DGsjVwK2e4u"
    "ElvbDi+TU32cZg3diNOyAp97OyKiSIFFLggh+mywTqQSO8CjuOPTVz26P3P1XPFv7P5YHHJmzWc32ryphBj4ZCEEgcJIfxVr11Sx"
    "fqiG44brOGFdHRtH6li/pob1Q1Ws7q+gXlXz7mLOEDbtjETKqMUUSRuSzvL7fUljFFxAv42wTMAbqXkRDYGcHZLgVHAbcegXXWrr"
    "jOCJE8rNbwAXon3k6H2R3M3LFwFlwIMoc60CRWhFghdtbODLHzoXA31hdywQJ8AsT90AmAgIaPGtEKVndWwjy01Jbr6QWbDtE/VY"
    "fuDzAh4FjkCQU0NAhpmj+YFnX/VOMdBjBohS8CXL4adGmhPMgcTAE2KjL9H58UIAwkBl4DMXq3ZTe4ASybGyP4m3Y9U75gagHSaG"
    "lQ8QlKeLlwV4M3bDGiIyHAp4OM7KCfnj1WzkAMyYgJnLN7NjhlcAJ8mTduOQ5KKe8t0ZP6bM4COlQIqRpCUWL6aXFX+7uCSHjjyG"
    "n5N4IuliHC4H8JkNQIAGRIbDcuBhfzFDGgi7bp5bq288D3YsfruiLt3ByrH2KbX6lUr+vVL72ezDMGpBSxdfYtRm8Q1nxxvflU1r"
    "IJES5iJYAeDd8D6FvhLjQvJHONdlTmlWXgbmD/rYYTc7e2fuflsaxOJfJWpBHWb0CyCnQcHUvTTczO6fQiUV0YaoN+sNCR4D0OMO"
    "Lhfwnta50N657knYyZiJ5wtzMeLnpoQpr9zJLG8jgJP9W5nWP2XPLWb7l4NM1oJzfyLNGJ9qY+/YLPYcnMXTew7hmb2H8MCjB/DK"
    "lx2H913z8iTOYGJtbgozUeRWFcOIUMZRBbvSCisGfHp8KJabB0/NnacqtwC8u0ByGyEt3LQDPnkcNzP4TBtApTZArgp6Bdn1Knwg"
    "tyPGxKEO9k20sPtgE3sONrFrzwye2TeNPQdmsH98FpOH5tCca6PTiaAgmJicxYs2DngSfm6cxOkXECo8toCn+ZpJlgf49Piw/CRs"
    "lXPbdX+cewVG/J9gBIJS3UhuijdvsclEPlJXLcmsmRKApFQFmNLE/Wl1GBPTEfZPtrFnrIU9Yy08s38Ozx5sYt/4HMam2pieaWOu"
    "3UEUaQhrKDAUMRQEtWqAWliFcJA06EaoVQKvEUhWHYQRCs4MvUTzp5vAzDFLvgi6uYOHG3hLBRTeVFIBJK5ed5M8XkkAYxFQ9pdg"
    "B4DMJywVQOX9K3Ntxvh0hH0Tbewei3/3jLWwe6yFA5MdTM50MNPUaEcammNjVCkgIEFAgnotQL0ah3OZNVhr6CgCaw3WcdRRc7xw"
    "NUtJ74DdskaFdnHKtTwbqUufV1BaPXz4gU/fF1qi3pP8KVj3nuJDEbc4M3lMjigjMcKqRhIvBRtGrN8NECU/mgWBIvz4wUl8etvT"
    "0AxMNyN0onj3KQICBYSKECigXlPoq6m8ElkkBps5C/3GqV/HWDMu0lqk/iCy08FE3qJjt+xYPHrfrh5ePuDTzRqKQ7SQu39mnh/F"
    "BglxjT+3oSOP+llBG+TZPTOXn6d84/+gTDuheOcPNTV2j7WxdrCCvppCf11ZN49FsgROVrDC6b8TpUMUR+hg5B6sRUdZwRHNa3E6"
    "nAVuR6kUawX8lUlYEeDTY0Jfj714kj92CTN7EkR2ZjD3+dPgDzxdFuLk9ou7jqwUjNHSpAi1CmWVOlrKe/3SBSapG2akjNNzZq0v"
    "hFxFWTUI5eiTEwchqymFbFFPSW2C2IujSDaxvMCnnxX6TyJ+UgYpNnK6ZeFWvj8J/6ZeEIlZyuW5yeSRBqWMJ56+P7dg1BW1hRZv"
    "015LjE/Tk4BltoC6hILtvkX3OqmkQrhsx2N5gPcsgrDYv8bOYzMAJAVRL57GDDe4RGWdNuTG9FGoAezexF4En6zqbbH4PihZhZZ7"
    "biyKTEAQck/FXpslGah0sYs/+mt4AlbhkpUZNAGiZQc+Pb8TByjb8bArd8UgdPC2f3PWEEGZCqBMXJIb8iTx7twuvAYlS8pXZ2e0"
    "aRWaNwvquaR62O3/9z1vl6Bby96oNRRPjaCvkHU5gPfFF0Jf7b+UqACr+bPQbSuZOCT3wigvrRWzroZ8IMsCWCzE6hsQT/Wt2a8n"
    "XoTFyM1JkUquK/g2/Yz4GmkS40JKOQM8FHSelvbDAryHT9EfB3D9eJPGxRLz7DR6OCqCxGqhymNCYtTfw2jx9rNtoFvvfuFeSvkO"
    "NT6LCrVy9sPepZArCX3uHGwVUKgNlVLuouUCPlWPYZFqjR1SB9hULWWt4L7OHhF7x5HHuhXJtF5BdJsh6FJD0PO6cyNIigajeBlE"
    "xFgYJZ5QqQvH9iIQPzudbR+IUT9ormZaduAzFVCMA4if2AC25S9eFWAbimmJNJHfX0ZZvaHpRpbsfhGXboU8IJmWNttso57vbJJR"
    "eRthfNciKKGu8SQtsk4iLK+O7wH49H2htwi0cGFcQtzIBb7e7Pi0+LOYC8kCM3EWjezWc0l3rKfMyluMYQevvEabuDfPTd6UGLNu"
    "B5RXLZjdR9zjjkehILQb6eRyAG+FgotvYksFFEidpBt/j2s72ClwckieJSOLIIfuhRyGEdcwFLtqGWXcfy6ppHnNnBFV2P35aY2D"
    "2TLG3oUo4gbOnPY0Ic+ipd7jAMsEfCrtHBXQrf3bFyRCMT6QWb9snTNrzxaVnIOM9jHKPIv0MRk2hnSTAGJQ0Fk2lqH3C7wFeV4g"
    "b08XKBIwCRSll5dWP3HpQszqASyOoGIdgt0tJF28AjFqCZYPeCcUXELVWkLTWmDsQjmNGxmhTiLKGjBjAAASSlQJxb2rzBCi7PUy"
    "3SsF0V0kaiveoLxZVUSgEhc1YkarE6HT7iCKIrCOAGEExFAkCLJ4hszrBYhDCVMgGnKNQ5IV3fHFUHC3LmC3z16ckjAPs1ch5uzW"
    "5YOhWEEo2e0W4ImRxJT2sBg8BP56fJN91BcHgOQ7NF00qXSZaXbQbkforytsHK5jeHAV6hUFYY2DE7PYvX8K+w4eQrvVQbvdgVLd"
    "pJC7aXwaSezMhrcZpEtl0FKBLysJK0aJTFZPT5KopEXcWhTkhh3JKIBhgFWsJgQQjrNygiQ7lywESQxG7uIJQMQo0fJYYBZpJSMg"
    "YLbVQaejsfnUNXjdeRtw/hkjOH5tA/WqXfAxPjWHR3eN45/vegpfufVeTE23/DaAcNGwhCfkS2WivozjcPmAz+IA5SVhPq+AvW6T"
    "11dOqmOEJEmnpnFvynY6J7aeygCnpP40CRarVNj4JUBMKsXwN+EVbYBAAVPTLZy0sR/vuPI0vHrzer9aSWoHhwbruOCsjbjgrI34"
    "gytfhiefGc84Aey6QIP1rMAc7ov8JcBT2Y5H6SSUwwV815Kw3LhDKYGzlEXrnNfShk8paBROPAICgaFAUOBYRCb6Pw40poaYpw6H"
    "EyuexUk0S4G5VBEwOd3Gr505jI+97RysalSyYhC7e4gc6R4vnvXD/Vg/3J91JPskTM6NXAzq5RRDZHk5Zppy2Xf8fKFgL5ctMP8A"
    "B88Np9QTMK1fFrAiBFBxnZ8I2u0OWOIUkQoChGGAaiVEtRpCBfHikDIJwJy5Z5aN7ohVIsFsM8JpJ/TjU28/F321IOvu7dYqli8I"
    "ShaCrzcgEWXzxQGMmUV2jqSE6n6ZgZ8nDlCkgxMrB+CLHPrSxXaiJFDxDZ+ba6PVZvQ3qtgw0o8Na/sxtLoORQrTcxEOTrZxYLKN"
    "6dk2hJTNy2NFijWEg4I4drtsSASR1njf777EAn8hP3l9olmelpSVodwAlEIYHMVaQMEKA59HHUtKwuZj5eZ5m0nSkvD09SAgRFpj"
    "8tAcztg0giu2bMLF55+IU05cg9UDVevGzjQj7No7jZ8+uB+33rkLUzNzWWtYfveSQk7WMTGlJ0skiXhvtiKcsrGBzacNZ8weS/1J"
    "y9croTLsEF9msiwq6LaGrSzwpaHg7hXCvlyBeL68UQ6egN+c62CgUcGH3vUqXH3ZS9Co24QMbBhf/X0hzjhpDc44aQ2uuWQTfvbQ"
    "AWjNCENl9FgKRMfl3OyzASQnmWq3O9g4XEegYu4fwtIXwFyrg/sf+hV+tWcCYajA2uBK9Oh+8oUGnHjBSgJfUAF+ujT27n5xjUMp"
    "48CJja/mXBvHjTTwPz92Gc7cNJIxbJDDAOKycYjEncGvPGu91wZgHUF0EBuK5KFmS3IRJBpTM60lzsnLxb4iwqNP7cclb/lrDPRV"
    "MdBXhda66+4XbwGpj0p+ZYBPH4dWBbDPH3WrgiFdMofFX60FtUqAL3/sUpy5aQSdKN7J3cRw1j1Eec+/a3zF5d0RmAPYToL9BbUA"
    "1QB46IkD2HNwFhuG+8Aii+43FBZQqHDn3U9AhFGtKLQjXUTaSICRN0RRNs5uZYBPFbgSh+GzO4lxkt4txOndlGn8PqUIE4fm8I7f"
    "24yXblqLTqRRCdWCdiGhaHkzS9y4oTW01mDdAesokQg6fswRtNbQugOCxuTULG785i9ARFk/wIJ3v2aEYYAD4zO48et3olGvINLa"
    "YAmBzUFYkl0s3lNxCLkd3iW3T8NswvESc0rx+BJi6bBn2nJnSoeUegS5/RBpwWB/BVds2QQWQaAUDsePUoR6TUFHHYgOCs2acGhg"
    "tTAG+hS+8Z2HcMoJq/Dm335pBmiR6BFe7iAWQRgoNOc6+E//5WvY9ewYVg/UkwXg7mqxagwLgSHycwQu+47vFgouJzH2D2giTypW"
    "LN8baHc01g/VcdzafigiyGEAn4jw4OMH8eBjB6DA0FEHLJgnBBwD2FcjfPTGO7F73xTedfX5mSEqVjjZbv4OAhW3qoPw4KO78f6P"
    "fgs/ufdJDK2qo6MjJ35mVP+6TCAlZBHPFfDp8aGt48vYq0tax9ypIZYOjLNos3MdzDQ7GGhUCwM4FvMTRRrv+uT38ez+aQz219Dp"
    "dGxySWcnitjta40a4Qs33YXv/79H8abfPhu/9eubcPz6wVKbhEVw/45f4eu33o1v3HY3ZpotrFlVRyfStg4Xz2xilznc2f3PJfCS"
    "l4T1SFteEvoVwNMaFq/qSqiw9+AM7npgN97wmlNjkRuoRVrfsSG444kD2L1vEgN9FXQ67ayZw6sCLMp6ycLGqxshnnz6ID782e/i"
    "hi83cNZp63D6SevwguNWY1V/FQLBnv2H8NjOffjlvz6LBx/djZnZFgb7a+jvqyKKIkc7iifFSyVj6tx09QoCb01US+y5Tf/+WzI/"
    "QSE7swDNphH2pIQ5i7/PzrXx0lNH8O2/vgqVUIEF8/L1+XahsCAIFN76kdvwzz/bicH+Wiy2Lf4+D/OmVX4myWSPhLMAgla7g2az"
    "hXYnMnILDOa4vL0SKtRrIRTFgSxhw18v7H5n6pDV9GGM0PZOMltZ4NP3BcOnX3Xt/LTlyNlCHbuApGwmb/yFahWFJ5+ZwNO7J3H5"
    "xaclN5KNpEp34ONu4FgPf+JL/xc33f4ABvsTvzsb9SLZSJd07EwKJnP+77QNHDr+q3UEgqBaUeirBkm7eIh6LUCjFqJWDRAGBGGB"
    "Zp2ziVupcqP6yOvyGTu+LPL3HABvxwHmaUeej8vW7xXklCtDg3Xc9O0dmJyewyff91q88PjVlmvlIfjOOYICwoHxWXz8xu34+28/"
    "EBtfnXbWuycug4xHkuXlZsZjNsrCmK3HMGnkrXIy2GSLli6nkkJPQ/cLyplAVhj49Hg65YqbZb5gQWFOkGfeXrGW3vZlg4AwOdXE"
    "yFAf3nzFWXjj68/EGZvWdZUATz4zjtvueAhfueVePL1nEkOr+zJr3e42dvsPnYkgYqsmERP8kufFnR8gnrJyW/GkVLviCwGSXS/4"
    "XAOfpetPufwb0vuOZ2vsir8O0BkeYS4CBbQjjUPTc1g9UMNLT1uHs05bh5NPHMK64X4AgvHJJnY+O4Edj+3FLx/di7GJWQw0qqjX"
    "Qui0gsTp1KVCJYArXu2yLVMiFIxEo7TLGiKRESw64t1kgin0JzjjYkqyfs8F8FmH1CmX3ySFDyllr3YkgTkzEL7oV7FekBDTtOiI"
    "0Zxrxe6U2Uae1BJUKwqNeiUxHCVJ4hTbtLOiU3dQY2HHOgu0DHiz2FTMsnI3eZPaeOKj/DBo4tLj6QgC3qoKZiyMr76kCCR1K1C0"
    "B8RZRDqKH/f3VWMiEMrBSbuH0+BNJ4oKU9vM3lt2mjwLQ6SlZJKpKREK6gJGyBZWu1dxKil5+wGsqqoC0+pzD7wTB1goX32JjWA2"
    "XrrpTU9MQbNAm9M/fV1JzggZESmZ8O0mVxzwStSB3RnkAd4B3xo/5XYkucSP842NXWngPcf7KWLmpS2X3iUG7ASRlLQ9UQmlqdW6"
    "LT4GEF9vXfHGFbp4LFtmfuD9kz08Vj2Rhwq+S8j3OQK+EApeOF99cbeK06/n5gukdDpGOknFU1ziHRDtmcDVlXXbNOr8RawivnC2"
    "Z0f78vkWFSyXMH4dWcBbVcGLH1Qg/jJmzyIQN6IoxYbNrJuosGsclWDWGnpL2TzZOee6pFTaoTg0wzvkCZ58Pqy5gEcc8CIFNzkU"
    "WeqECj8A4rRskRVJhKcTBl0+t1gzZ80KnJcKxZZwUlIKX5yW4iOPkKI7ByqhejtcwItnQS8W+HlKwhbOVy8ltYQoECGTA17XfgMx"
    "uoBFSnvnXPdPPB023WvuyoAv7myvH08utQ5627ErvuO7lYQteUJFSSg47YFwdjV5dHuRraXspjrnZpTfYO8N9EiGeXe8f0EhbXYt"
    "jIM98oG3qoKXPqjAS0WWKWwRH0ePqcdLvAYU7QQqLDz0wKgBv53gnZGEknk+9gTOvC28bMzOkQ18+gmhHOYJFURgEVEsKR+KeAg7"
    "xLGSfcRJuZ1gckVyWeTNYy/4O27gBHLEKdsST87eonxOR94wWJR33MsRCrx4QsGFkrAl8tVLq0OqEmjUK+GMgImEiqQHXm/CGPHu"
    "rVNkx9vosY7RuwD8jBzi+u6OPZGeZW6u0+hoUdUwjVwfecbdfMCXxAEWP6gAEIk06MKXbbzzT95y4R0vOmFoJmIuqbPSAAJA6SK1"
    "z5J+DuuHeT8+DJU88PAzqz/1+Vsv/eW//mpzGEBEhI6WHe9iSi/6zS9KtzjAvLTlidhvR1C/eeELv/fVv3jj1wD0x2NoD0sd6JH2"
    "QwAiAJ3Xjv752+/5xa7zaxWwZOrgCAbe085XGgdYAF+9aA21uhFMfeHaK74DYLDV6gRhqI5F8AEAzVZUGWjU6FMf/v3bLv+Pn36Z"
    "1rpKRxnw87SG9c5XTzHLC60bbuweHKjNtjqdeq1WYRzDPwONQGutq684d9P4msHa+P4D0xuCIK0OODqAX1BJWFcSYxEiEKZn5lbF"
    "iv3Y/9FaUxAEPDY2XW022w0/+SSOQOCLLrJHBSxsUAFDKFAsew82j//8V//lpe+65pV3Tc+2hirBsasCOpppoBGM//kNN182MTW3"
    "qlaJXd8jd8eXM5GFpSdZAG15wgUgN/ztnW8aaFTaf/Afzt9hDMqUY8wARA1QH//sNy/62rfuvLISSJLNPrqAz2IgL7j4BjkcfPWU"
    "dOKKCE46YfUjw6sbY8ysyM2lwyV9csK5QEnBRbeaek57nM2Ikb9RBF1mC4D95+D8+pUi3rNvfMOuX42dHKiEVFKOPuAdgoilDioQ"
    "sAAKIkKgJ56eePFjOyfmMS4XUn3US+sa5jnW1/4uJW3xvnR1/rwioBLG/j/L0Ql8eu7wcE6oSAMiFQWGMppJllCwUFbN2kuErVs+"
    "fmHl2UWJwQJ1dALvxAF8oeCl0ZYDQlCFIQnGcB4xB/XAyK9Qeu78sf94tyS49+PF+Sz3/GJ9ljnZyz6eyOH6J7LKwuzJYJJNK8sa"
    "MlB2PAyqfGPKhhAE2qDMWxrw+dAohyhy0cAnX0JYI2rNGQ2jLq9AF3HbRVTPd2x5F3OxsaN4Xd0qi8oqo1EyaaVczVgUeuZ3Ki2y"
    "te2aoNYHFYQQ1gUyrIUCn5eFH6ZBBUQE3WkhqNZx3LkXoja4xrD17N5BclOxpcyKxbo88tXalRp1bhk34DdKUUIzW3hnfnwPx7jV"
    "yuRNQ6MLzW1Ksi1oT49j370/QmtyL8JaI+53BBYNfLr4upaE9cxeTQTdbqFvZD1efOU16F+/bpkcsKPEUZTiSDxZwtdKP+7k33oT"
    "Hvi76zD26D0I642MoHIxwHctCVswbbkwSBFOueQq9G9Yh860Bui5QuzYjD8JC2rDIzjzzR/BTz/5ZnC7iZi+XBYFvLckbDF89UQE"
    "3Wph1YknY+D4ExDNMCj4NxERXlnBooDOjEb/hrUYeckF2H3X7ag0Bm1CqQUAX4wDLHpQQUzZqirVpG2LnkdruRYBxfc+qDdiPgSY"
    "01IWBnxeErbECRUiAAUhZvY9g87MHMJ6DRxpEKnnEetJIUkPZkU8UIMUoFvA5BO/gAqrSWHN4oC3J4aURcd6ZK9WQYD25Bh2bb8N"
    "p10xChUGXor/Ize6f+RfAFGAoAY8/L/+DlNPP4RKYxVE60UD740DLJavXgQIanXsvfdOdKansPEVF6HSv6aHxS2974OemR2lt7eQ"
    "9Hri3s8o4hletZRrRDaCL2pO4pk7/wG7f3Ibwnp/Av7igTeHRqUztZfMV68qVRx8+F6MPXIfVKW64Fbl7lNL0GPYVA5fYGvesKuf"
    "H7nXm9+Nx99ti+N2Cxy1EfYNGCyuiz93+iAUyBhAIwnnOi2Vtjys1eMvxtylS2j+mytdQOveaTvPzRXf6Nj5mkh6yD9Ys5V6zH/0"
    "FA1NspCVKoJqLQ4A9VDvPx/wccBZxkKwjJGiETlMfPWZWxIP4TVauI0vSPnOy+YJwp3c7XL/ODfeGEeTXbfJ2EHmUGrjeMpuCPkX"
    "pUcFwgG3bLpX2RBolHADFdSg77jcRov5kZYEvGNa8lgIRI+BaqdBCwtJsNRhRBQX8CtmSdMb6La4yPnc5d2Zxo4ixE0sLOpIys4t"
    "1aqfH/g0codABI+FIvIAAZdac3kWT1surUhUNQD66sEM0qYJKfby+VOnZTeIS4oa09RseT+Dr+eRIJibazfakahqhey6/mMaeMe1"
    "BD0QAnKXcIQk37gU9mrRGvTr55185wfffukdJ79g7UwUcZoYRlZwowDwcvuIPE9UTckvH3pq9cc/8/eX/nLHzs2V0F4ExzLwWXNb"
    "PJLtLjrxwg+fEHX0QyBaBdESt+ItjMSYAG53RP27V5/xvZu++I6joTGEkDR3vPry97/95/c+en61qpgTdXDsAm8YgMKHEOAMAoDj"
    "zvvPPyRVfw1HcxqEYCEkxgQRzUL9/dWp+/7pY9etGezrHA2NIc1WpAYatbmf3fPQukve+KH/GrGu0rENfHqMJgoDFn1Hc+K+14ZJ"
    "DOAWInqNwQTdO5ctIJEWWj+yaveawb7ZVuvoaAzJmjvOO2N8zerG+L79kxvCkOLmjmMSeNu9UMAtSY4Jgii6laPZNoDAGO/d22gS"
    "ESISzEzPHlWNIXlzx1S1OdtqEBmUsQatbPG7i2deMHtGwhTH72TzFcRhWisdF+Mf0L008CkQ0e1Q5FYAEmB0NJj54d+OD2z4tc0U"
    "1M6A7miB0eg4f7ElBQSZmm4N1uvhzle94vTHp6dbDREhrfkI+I1Ia134bXU6qlqpjP/ptTde/C937Xh5JaS4uePY2/Gu+FcA/8P0"
    "5P3/AxgNwswq0vI5UdHvSD6rq+cq2/T2/MUX/vFNqxr19luvvvhIbgzJmjs+ev1XLvrqTd+7MgghnM2uPxaBN6x/CCnw55ycxVYF"
    "XMfrznn3D5SqvVZSY3AB5dVE8SxAQHDyC9Y+MjI8MKYjVvYX4fmZPYz3McPD+eMSxBaLJ4uDLsxGkaS5Y+/Yhqee2XdyQKkiPJaB"
    "t4y/HzYn7ntd6pDHEmB0B2EbIMwfADp3p2S9GRd2D3RnwoJAxc0Sjz2178WPPLG3S5LGPb5LIkQWkieYPwGUTRNXhMz/l2MZeJOj"
    "jYVEfyB+apSAbUaofXQ0wLZteu3Zf/yXQdD3Lo6aUV4v0DsHThLf5UUlahaT6BGDdayEpo6AQml2ArTqKbN49AKffn5EVAmFo8/P"
    "Tt73bmA0ALZptxqBgK207sz9DQlwnyK1SXSbYwF59JEfHbt+/MLLSUGBEuHHByrtzfv375g13QlliYnRHbR/xxemGe1rwKIBFZO2"
    "l0ywtF0aBjzTMMUY2eJ3ezzHG25Pt+OL7phv6ukx6c4tRPTHA5W0vmb//h3TsejPT2777Tt2CLZsDZt33bCrsW7zAQpqlwt3onih"
    "GLmC53f8EbzjLUs4Fv3gdzenfvG/gS0hcLs231QM3OzcztiyNZz92Wd+2jdydr8K6heJzheByPPAH+HAm+BXWKLrmxP3fTwGf3vk"
    "vtEfudu5XbBlazh79w3frY+cNajC+m8Id3RiM1BPJMjPA/9chUAkdvkqFZHoM82J+z6QgK99by4P3e7cLhgdDZrbv/ad+vBZ/UpV"
    "LwJHqUNNzwN/xAGfMG8QJf7+9TH4owFwO5ddVPfY/Y4dwOho0PzR1/+pb+SsAyB6PZEKwDoSOjb6448N4GNXL2nJ0gL9nubE/R9P"
    "3D3udmG9FaVv2RJi+/Zo6MW//ypC+DekwtNFz0lSqhPMX5b1PPDLCLwGSBGFJKIfZuI/nBu//8dlOn9hEiBTBzsZW7aEcz//x519"
    "Qxu/IqgNEPAKUkEAjjiepifkVhU/D/yy6nkGCERhkAw0/Hw9mL760PhDj/UK/iL6YvII0vBpV18AoT8D4fUAQbgDCEcJ/YdKF8Pz"
    "wB9u0CEAhURBGiP5Lpg/0py6/y5jU+vlbIwiYFSlC2H1Kb/7ugD0NoG+klSlBtHJOuD0gsmIIVDPtfGLaQbpBfgeyZOeY+Cdk5OK"
    "jTuV2N+6BdAtJPKlmcl7f2BsTl7oRS6hM26rAq6VtMdqcNPoqUpwGUS/AcB5BFqTjgwxR7cvvgtnJXd8+ZyBFe0XJEqqdwUQmRDI"
    "PQBuZabbW1P3Pma8mRZLlX4YWiNHEztiWyZ2hk4ZfSHr6DyCXAjhswHZJMAQIOtKgTuc7VviG0dzRO94Z/vTfoKMC+hxQB6AqJ+I"
    "onvmxu/Z1e2+L+bn/wM3EHimgrSx6AAAAABJRU5ErkJggg=="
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
