"""LiveLyrics launcher: checks GitHub for a newer livelyrics.py on every start, downloads it,
then runs it. The .exe is built from this file, so you only rebuild it if a *new package*
is ever needed. Everything else updates itself.

Where the repo comes from: repo.txt next to the exe (one line: your-github-name/your-repo).
"""
import importlib.util
import os
import re
import sys

import requests

APP_DIR = os.path.join(os.environ.get("APPDATA") or os.path.expanduser("~"), "LiveLyrics", "app")
UPDATED = os.path.join(APP_DIR, "livelyrics.py")
BRANCH = "main"
TIMEOUT = 4


def here():
    return os.path.dirname(sys.executable if getattr(sys, "frozen", False) else os.path.abspath(__file__))


def repo_name():
    try:
        with open(os.path.join(here(), "repo.txt"), "r", encoding="utf-8") as f:
            r = f.read().strip()
        return r if re.fullmatch(r"[\w.-]+/[\w.-]+", r) else None
    except OSError:
        return None


def version_of(text):
    m = re.search(r"^APP_VERSION\s*=\s*(\d+)", text, re.M)
    return int(m.group(1)) if m else 0


def log(msg):
    try:
        os.makedirs(os.path.dirname(APP_DIR), exist_ok=True)
        with open(os.path.join(os.path.dirname(APP_DIR), "log.txt"), "a", encoding="utf-8") as f:
            f.write(f"[launcher] {msg}\n")
    except OSError:
        pass


def bundled_version():
    try:
        import livelyrics
        return int(getattr(livelyrics, "APP_VERSION", 0))
    except Exception:
        return 0


def check_for_update():
    repo = repo_name()
    if not repo:
        return
    current = bundled_version()
    if os.path.exists(UPDATED):
        try:
            with open(UPDATED, "r", encoding="utf-8") as f:
                current = max(current, version_of(f.read()))
        except OSError:
            pass
    url = f"https://raw.githubusercontent.com/{repo}/{BRANCH}/livelyrics.py"
    try:
        r = requests.get(url, timeout=TIMEOUT, headers={"Cache-Control": "no-cache"})
        if r.status_code != 200:
            log(f"update check: HTTP {r.status_code}")
            return
        text = r.content.decode("utf-8")
        new = version_of(text)
        if new <= current:
            return
        compile(text, "livelyrics.py", "exec")          # never install something that won't even parse
        os.makedirs(APP_DIR, exist_ok=True)
        tmp = UPDATED + ".tmp"
        with open(tmp, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
        os.replace(tmp, UPDATED)
        log(f"updated v{current} -> v{new}")
    except Exception as e:                              # offline, GitHub down, bad file: just run what we have
        log(f"update check failed: {e!r}")


def load_module():
    if os.path.exists(UPDATED):
        try:
            spec = importlib.util.spec_from_file_location("livelyrics", UPDATED)
            mod = importlib.util.module_from_spec(spec)
            sys.modules["livelyrics"] = mod
            spec.loader.exec_module(mod)
            return mod
        except Exception as e:
            log(f"downloaded version failed to load ({e!r}); using the built-in one")
            sys.modules.pop("livelyrics", None)
            try:
                os.replace(UPDATED, UPDATED + ".bad")
            except OSError:
                pass
    import livelyrics
    return livelyrics


if __name__ == "__main__":
    if "--selftest" in sys.argv:        # used by the installer build: proves every package got bundled
        try:
            import PySide6.QtWidgets, shazamio, shazamio_core, sounddevice, numpy, requests  # noqa
            assert callable(load_module().main)
            sys.exit(0)
        except Exception as e:
            log(f"selftest failed: {e!r}")
            sys.exit(1)
    check_for_update()
    load_module().main()
