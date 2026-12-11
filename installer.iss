; Inno Setup script: wraps the PyInstaller output (dist\LiveLyrics) into one LiveLyrics-Setup.exe
#define AppName "LiveLyrics"
#ifndef AppVersion
  #define AppVersion "1.0"
#endif

[Setup]
AppId={{B6F1D6A0-7C0E-4B1C-9D52-5F5E7A1C2E11}
AppName={#AppName}
AppVersion={#AppVersion}
AppPublisher=kensonnn
; per-user install: no admin rights needed, and the app can keep itself updated
PrivilegesRequired=lowest
DefaultDirName={localappdata}\Programs\LiveLyrics
DisableProgramGroupPage=yes
OutputDir=installer_out
OutputBaseFilename=LiveLyrics-Setup
SetupIconFile=livelyrics.ico
UninstallDisplayIcon={app}\LiveLyrics.exe
Compression=lzma2
SolidCompression=yes
WizardStyle=modern
ArchitecturesInstallIn64BitMode=x64compatible
CloseApplications=yes

[Tasks]
Name: "desktopicon"; Description: "Create a &desktop shortcut"; Flags: unchecked

[Files]
Source: "dist\LiveLyrics\*"; DestDir: "{app}"; Flags: recursesubdirs createallsubdirs ignoreversion

[Icons]
Name: "{autoprograms}\LiveLyrics"; Filename: "{app}\LiveLyrics.exe"
Name: "{autodesktop}\LiveLyrics"; Filename: "{app}\LiveLyrics.exe"; Tasks: desktopicon

[Run]
Filename: "{app}\LiveLyrics.exe"; Description: "Start LiveLyrics now"; Flags: nowait postinstall skipifsilent
