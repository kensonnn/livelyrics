# LiveLyrics

Always-on-top live lyrics for the music playing around you (Shazam + LRCLIB), with optional Spotify linking.

## Install (Windows)
1. Open the **Releases** page and download **LiveLyrics-Setup.exe**.
2. Run it. No Python or ffmpeg needed: everything is included.
   (Windows may warn about an unknown publisher because the installer is not code-signed: click *More info*, then *Run anyway*.)
3. Start **LiveLyrics** from the Start menu. It keeps itself up to date from this repo every time it starts.

## Making a new installer (maintainer)
Go to **Actions → Build installer → Run workflow**. About 10 minutes later the installer appears under Releases.
You rarely need this: to ship a change, edit `livelyrics.py` and raise `APP_VERSION` by 1.

## Run from source
`pip install sounddevice numpy requests PySide6-Essentials shazamio`, then `python livelyrics.py`.
