# LiveLyrics

Always-on-top live lyrics for the music playing around you (Shazam + LRCLIB), with optional Spotify linking.

## Run it
- Build once: put `kensonnn/livelyrics` in `repo.txt`, then run `build.bat` (needs Python 3.11/3.12 and ffmpeg on PATH).
- Open `dist\LiveLyrics\LiveLyrics.exe`. On every start it fetches the newest `livelyrics.py` from this repo.

## Releasing an update
Edit `livelyrics.py` and raise `APP_VERSION` by 1. Users get it on their next launch.
