@echo off
REM Builds LiveLyrics. Run this from the folder containing livelyrics.py.
REM Needs Python 3.11 or 3.12 (python.org). No ffmpeg needed.
REM (Most people should use the installer from the Releases page instead of building.)

python -m pip install --upgrade pip
python -m pip install sounddevice numpy requests PySide6-Essentials pyinstaller
python -m pip install --upgrade shazamio
if errorlevel 1 goto fail

REM Make sure the packages really are visible to THIS python before building.
python -c "import PySide6, shazamio, sounddevice, numpy, requests; print('All packages found')"
if errorlevel 1 goto missing

REM Remove any old build so nothing stale gets reused.
if exist build rmdir /s /q build
if exist dist rmdir /s /q dist

python -m PyInstaller --noconfirm --clean --onedir --noconsole --name LiveLyrics --icon livelyrics.ico --hidden-import livelyrics ^
  --hidden-import PySide6.QtCore --hidden-import PySide6.QtGui --hidden-import PySide6.QtWidgets ^
  --collect-all PySide6 ^
  --collect-all shazamio --collect-all shazamio_core ^
  --collect-all _sounddevice_data ^
  --exclude-module tkinter ^
  launcher.py
if errorlevel 1 goto fail

if not exist repo.txt echo YOUR-GITHUB-NAME/YOUR-REPO>repo.txt
copy /y repo.txt dist\LiveLyrics\repo.txt >nul
echo.
echo Done. Run dist\LiveLyrics\LiveLyrics.exe  (keep the whole LiveLyrics folder together).
pause
exit /b 0

:missing
echo.
echo A required package is not visible to this Python. Try:
echo     python -m pip install PySide6-Essentials shazamio sounddevice numpy requests
echo then run build.bat again.
pause
exit /b 1

:fail
echo.
echo Build failed - see the messages above.
pause
exit /b 1
