<#
.SYNOPSIS
  Reproducible Windows x86_64 release build of LeanCalc from pinned inputs only.

.DESCRIPTION
  Runs offline. Every input is a file in -Deps whose SHA-256 is pinned below
  (and in the [platform.windows-x86_64] section of veriapps-build.toml):

    lean-4.35.0-rc3-windows.zip          Lean toolchain (lean.exe, leanc.exe = clang 23 for x86_64-w64-windows-gnu)
    tcl9.0.4-src.tar.gz, tk9.0.4-src.tar.gz
    zlib-1.4.tar.gz, libxml2-2.15.4.tar.xz, libarchive-3.8.11.tar.xz   (XLSX/ODS reader and writer)
    msys2-base-x86_64-20261120.sfx.exe   MSYS2 base (bash, make's dependencies, coreutils, sed, pacman)
    *.pkg.tar.zst                        MSYS2 packages: make + the CLANG64 clang/lld/MinGW-w64 toolchain
    python-3.12.10-embed-amd64.zip       CPython (runs check_proofs.py and build.py)

  Steps, all inside -Work (default C:\elc, wiped first):
    1. check every input's SHA-256;
    2. unpack MSYS2 and install the pinned packages from local files (pacman -U);
       unpack Lean and Python;
    3. build Tcl/Tk 9.0.4 (build_tcltk_windows.sh) and static zlib, libxml2 and
       libarchive (build_interchange.sh) from source with MSYS2 CLANG64;
    4. check the proofs; the regenerated proof record SRC/verification.json is
       shipped in the zip (a difference from the committed record is reported,
       not fatal);
    5. build.py --release: Lean -> C -> LeanCalc.exe, bundle Tcl/Tk, run the
       headless native test suite, and pack dist/LeanCalc-windows-x86_64.zip
       deterministically (sorted names, every timestamp = SOURCE_DATE_EPOCH);
    6. copy the zip to -Out and print its SHA-256.

  SOURCE_DATE_EPOCH must be set (VeriLib sets it to the commit time); without it
  the script uses the time of the source tree's git HEAD when git is available.
  The work directory is part of the build environment (Tcl records its install
  prefix in tcl90.dll); use the same -Work to reproduce a build byte for byte.

.EXAMPLE
  powershell -ExecutionPolicy Bypass -File SRC\release_windows.ps1 -Deps C:\deps -Out C:\out
#>
param(
    [Parameter(Mandatory = $true)] [string] $Deps,
    [Parameter(Mandatory = $true)] [string] $Out,
    [string] $Work = 'C:\elc',
    [string] $Source = '',
    [int] $Jobs = 4
)
$ErrorActionPreference = 'Stop'
$ProgressPreference = 'SilentlyContinue'

# Pinned inputs: file name -> SHA-256. Keep in sync with veriapps-build.toml.
$Pinned = [ordered]@{
    'lean-4.35.0-rc3-windows.zip'           = '60dc217df401fda0878efd0d5fdead952e4c7459ecab6d02f8348d7bfa12cf97'
    'tcl9.0.4-src.tar.gz'                   = 'd0aed49230bc02a65c1e0229e65f34590a4b037ec40d546f32573b467f7551ea'
    'tk9.0.4-src.tar.gz'                    = 'd7a146d2917eb8b5cc95276dbf0e3d03c7464d2b19c1675357857c989301dbb4'
    'zlib-1.4.tar.gz'                       = '02dd159783677a749c04adbdd02b55b8a2bcc7e054f51b76b549199a916ad584'
    'libxml2-2.15.4.tar.xz'                 = '98087fd181d9070724f3fbc65c7377db03038eb92bd882374daff44940138821'
    'libarchive-3.8.11.tar.xz'              = 'a3dc0872b1b39da34dc18ef1b944f0f11ffd37425d70ae04be679279f1cf43d2'
    'msys2-base-x86_64-20261120.sfx.exe'    = '4f6dadfdb2c9be5fc1938e30b635cb72bb4344c35e8b6fd225bc3250fcab5897'
    'python-3.12.10-embed-amd64.zip'        = '4acbed6dd1c744b0376e3b1cf57ce906f9dc9e95e68824584c8099a63025a3c3'
    'make-4.4.1-3-x86_64.pkg.tar.zst'       = 'af0bdba17f06fe037f0194069adaa31a8fe45f1a11381501896aea1fae37bd5d'
    'mingw-w64-clang-x86_64-clang-23.1.6-2-any.pkg.tar.zst'          = '892980a364ce21ab7fca91314a251cd4be3e59a2f13e74220e49794f8e274b57'
    'mingw-w64-clang-x86_64-clang-libs-23.1.6-2-any.pkg.tar.zst'     = '08dfeb3dbf45bca03bbdaf34a9b33c6735658ce67e2e7c259442e9daf74e9817'
    'mingw-w64-clang-x86_64-compiler-rt-23.1.6-2-any.pkg.tar.zst'    = 'e3b88cfab3c14acbc0e61ef4999e751933716ec45a41d381718c325a9f752e11'
    'mingw-w64-clang-x86_64-crt-14.0.0.r757.g7dceb7d77-1-any.pkg.tar.zst'           = 'adda974c8f17c180b9d9c254a3760713c410976a1d30bbfc6454c988447a408b'
    'mingw-w64-clang-x86_64-headers-14.0.0.r757.g7dceb7d77-1-any.pkg.tar.zst'       = '797cc480c5348dc7319392d15c7207a7b999158421a08edd8cb13b25f751165a'
    'mingw-w64-clang-x86_64-libc++-23.1.6-2-any.pkg.tar.zst'         = 'bb963d6011a3e3c196206395d7be1820be14d6adf5f0f66426e502cd8425d66d'
    'mingw-w64-clang-x86_64-libc++-runtime-23.1.6-2-any.pkg.tar.zst' = '959e157e201d521fb23e5ce60d72b948fa37eb0d9a101f52405d4b8de7d98304'
    'mingw-w64-clang-x86_64-libffi-3.8.2-1-any.pkg.tar.zst'          = 'e401c8efee63e5ce76b977545f7e2ff4cc35c706a69b9c11d8888c611291d52f'
    'mingw-w64-clang-x86_64-libiconv-1.19.1-1-any.pkg.tar.zst'       = '8d16ca846553838f36ea4098dc543e0261bc248f77228d6765f3419a2dfd48da'
    'mingw-w64-clang-x86_64-libunwind-23.1.6-2-any.pkg.tar.zst'      = 'd505026a0cbc05a67d194b523bc109cfbc476c706b136329c6498a814843aeeb'
    'mingw-w64-clang-x86_64-libwinpthread-14.0.0.r757.g7dceb7d77-1-any.pkg.tar.zst' = '5d05527bdd93c8e0520e9a5918163a8d72bde038d9f6eff3d4e8a7fc8f81d025'
    'mingw-w64-clang-x86_64-libxml2-2.15.4-3-any.pkg.tar.zst'        = '10fecf310113c94e1c318b54a42647b58d6d9df4cfa5673de56a5a7ad1f7af18'
    'mingw-w64-clang-x86_64-lld-23.1.6-2-any.pkg.tar.zst'            = '8a9a27de369479c7b79a19f1ca66cf6e99d258d04ab5a6606caadfde02562270'
    'mingw-w64-clang-x86_64-llvm-libs-23.1.6-2-any.pkg.tar.zst'      = '992948ac01628a3a415659f158d0ac01fb63c23a5493a8355727179e145b686c'
    'mingw-w64-clang-x86_64-llvm-tools-23.1.6-2-any.pkg.tar.zst'     = '9918cbb41705e73ec583b2f1c31603a3bb930b0e8c08f03a21e9d5071f84c181'
    'mingw-w64-clang-x86_64-winpthreads-14.0.0.r757.g7dceb7d77-1-any.pkg.tar.zst'   = 'ed4e16f08e713f0188a1b1b620da4a5ec575603a005bb728b87bd4dd63c4b8de'
    'mingw-w64-clang-x86_64-zlib-1.4-2-any.pkg.tar.zst'              = '346b9f1fec4339ed3a7ca0280de060bdfe8e52294193331c40629ca741a9b109'
    'mingw-w64-clang-x86_64-zstd-1.6.0-1-any.pkg.tar.zst'            = '2b277df2602e6e862800c261b0bc7fd479b00cc51e20bb2123191536ab10605e'
}

function Step([string] $Message) { Write-Host "==> $Message" }
function Invoke-Checked([string] $What, [scriptblock] $Block) {
    # Native programs may write progress to stderr; only their exit status counts.
    $saved = $ErrorActionPreference
    $ErrorActionPreference = 'Continue'
    try { & $Block } finally { $ErrorActionPreference = $saved }
    if ($LASTEXITCODE -ne 0) { throw "$What failed with exit status $LASTEXITCODE" }
}
# Find a pinned input in -Deps (top level or one directory below, e.g. deps\tcl\...).
function Find-Input([string] $Name) {
    $hit = Get-ChildItem -LiteralPath $Deps -Recurse -Depth 1 -File -Filter $Name | Select-Object -First 1
    if (-not $hit) { throw "Missing input $Name in $Deps" }
    return $hit.FullName
}
function Copy-Tree([string] $From, [string] $To) {
    New-Item -ItemType Directory -Force $To | Out-Null
    # /MIR mirrors; robocopy exit codes below 8 mean success.
    robocopy $From $To /MIR /NFL /NDL /NJH /NJS /NP /XD generated .lake __pycache__ tcltk-9.0.4 /XF *.log *.olean *.ilean | Out-Null
    if ($LASTEXITCODE -ge 8) { throw "Copying $From failed ($LASTEXITCODE)" }
    $global:LASTEXITCODE = 0
}

$Deps = (Resolve-Path $Deps).Path
# Windows PowerShell 5.1 leaves $PSScriptRoot empty inside param().
if (-not $Source) { $Source = Split-Path -Parent (Split-Path -Parent $MyInvocation.MyCommand.Path) }
$Source = (Resolve-Path $Source).Path
New-Item -ItemType Directory -Force $Out | Out-Null
$Out = (Resolve-Path $Out).Path
if (-not $env:SOURCE_DATE_EPOCH) {
    $epoch = $null
    if (Get-Command git -ErrorAction SilentlyContinue) { $epoch = (git -C $Source log -1 --format=%ct) 2>$null }
    if (-not $epoch) { throw 'Set SOURCE_DATE_EPOCH (the commit time, in seconds since 1970).' }
    $env:SOURCE_DATE_EPOCH = "$epoch".Trim()
}
$env:TZ = 'UTC'
Step "SOURCE_DATE_EPOCH=$env:SOURCE_DATE_EPOCH, source $Source, work $Work"

Step 'Checking pinned inputs'
$Files = @{}
foreach ($name in $Pinned.Keys) {
    $path = Find-Input $name
    $hash = (Get-FileHash -Algorithm SHA256 -LiteralPath $path).Hash.ToLower()
    if ($hash -ne $Pinned[$name]) { throw "SHA-256 mismatch for ${name}: $hash, expected $($Pinned[$name])" }
    $Files[$name] = $path
    Write-Host "  ok $hash  $name"
}

Step "Preparing $Work"
if (Test-Path $Work) { Remove-Item -Recurse -Force $Work }
New-Item -ItemType Directory -Force $Work | Out-Null
$Work = (Resolve-Path $Work).Path
Invoke-Checked 'MSYS2 unpack' { & $Files['msys2-base-x86_64-20261120.sfx.exe'] -y "-o$Work" | Out-Null }
$Msys = Join-Path $Work 'msys64'
$Pkgs = Join-Path $Work 'pkgs'
New-Item -ItemType Directory -Force $Pkgs | Out-Null
foreach ($name in $Pinned.Keys) { if ($name -like '*.pkg.tar.zst') { Copy-Item $Files[$name] $Pkgs } }
$env:MSYSTEM = 'CLANG64'
$env:CHERE_INVOKING = '1'
$env:MSYS2_PATH_TYPE = 'strict'
$env:PATH = "$Msys\clang64\bin;$Msys\usr\bin;$env:SystemRoot\System32;$env:SystemRoot;$env:SystemRoot\System32\WindowsPowerShell\v1.0"
$Bash = Join-Path $Msys 'usr\bin\bash.exe'
function Invoke-Msys([string] $Command) {
    Invoke-Checked "MSYS2: $Command" { & $Bash --noprofile --norc -c "set -euo pipefail; $Command" }
}
# Local package files only: drop the base image's sync databases (they need a
# keyring and are not used) and install the pinned files with pacman.
$PkgsUnix = (& $Bash --noprofile --norc -c "cygpath -u '$Pkgs'").Trim()
Invoke-Msys "rm -f /var/lib/pacman/sync/*.db*; pacman -U --noconfirm --noprogressbar '$PkgsUnix'/*.pkg.tar.zst"
Invoke-Msys 'clang --version | head -1; make --version | head -1'

$Lean = Join-Path $Work 'lean'
New-Item -ItemType Directory -Force $Lean | Out-Null
$Tar = Join-Path $env:SystemRoot 'System32\tar.exe'   # Windows' bsdtar, not MSYS2's
Invoke-Checked 'Lean unpack' { & $Tar -xf $Files['lean-4.35.0-rc3-windows.zip'] -C $Lean --strip-components=1 }
$Python = Join-Path $Work 'python'
New-Item -ItemType Directory -Force $Python | Out-Null
Invoke-Checked 'Python unpack' { & $Tar -xf $Files['python-3.12.10-embed-amd64.zip'] -C $Python }
$Py = Join-Path $Python 'python.exe'
Invoke-Checked 'lean --version' { & (Join-Path $Lean 'bin\lean.exe') --version }

Step 'Copying the source tree'
$Src = Join-Path $Work 'src'
Copy-Tree (Join-Path $Source 'SRC') (Join-Path $Src 'SRC')
# specs.csv: check_proofs.py checks it against the user-facing specifications.
foreach ($file in 'specs.csv', 'LICENSE', 'README.txt', 'LeanCalc.pdf') {
    if (Test-Path (Join-Path $Source $file)) { Copy-Item (Join-Path $Source $file) $Src }
}

Step 'Building Tcl/Tk 9.0.4 (MSYS2 CLANG64)'
$u = @{}
foreach ($k in 'tcl9.0.4-src.tar.gz', 'tk9.0.4-src.tar.gz') { $u[$k] = (& $Bash --noprofile --norc -c "cygpath -u '$($Files[$k])'").Trim() }
$WorkUnix = (& $Bash --noprofile --norc -c "cygpath -u '$Work'").Trim()
$SrcUnix = (& $Bash --noprofile --norc -c "cygpath -u '$Src'").Trim()
Invoke-Msys "JOBS=$Jobs bash '$SrcUnix/SRC/build_tcltk_windows.sh' '$($u['tcl9.0.4-src.tar.gz'])' '$($u['tk9.0.4-src.tar.gz'])' '$WorkUnix'"

Step 'Building static zlib, libxml2 and libarchive (MSYS2 CLANG64)'
$Isrc = Join-Path $Work 'interchange-sources'
New-Item -ItemType Directory -Force $Isrc | Out-Null
foreach ($k in 'zlib-1.4.tar.gz', 'libxml2-2.15.4.tar.xz', 'libarchive-3.8.11.tar.xz') { Copy-Item $Files[$k] $Isrc }
Invoke-Msys "CC=clang JOBS=$Jobs sh '$SrcUnix/SRC/build_interchange.sh' '$WorkUnix/interchange-sources' '$WorkUnix/interchange-build' '$WorkUnix/interchange' > '$WorkUnix/interchange-build.log' 2>&1 || { tail -n 60 '$WorkUnix/interchange-build.log'; exit 1; }"

Step 'Checking the proofs (regenerates SRC/verification.json, shipped in the zip)'
$Record = Join-Path $Src 'SRC\verification.json'
$Recorded = [IO.File]::ReadAllBytes($Record)
$env:LEANCALC_LEAN = Join-Path $Lean 'bin\lean.exe'
Push-Location $Src
try { Invoke-Checked 'check_proofs.py' { & $Py -E -s -X utf8 SRC\check_proofs.py } } finally { Pop-Location }
# check_proofs.py reads and writes UTF-8 (-X utf8: Python's UTF-8 mode, not the ANSI
# code page) and writes the record with LF; CRLF is undone anyway. The regenerated
# record is kept (build.py --release checks that it records these sources and ships it).
$Fresh = [Text.Encoding]::UTF8.GetString([IO.File]::ReadAllBytes($Record)).Replace("`r`n", "`n")
[IO.File]::WriteAllBytes($Record, [Text.Encoding]::UTF8.GetBytes($Fresh))
if ($Fresh -cne [Text.Encoding]::UTF8.GetString($Recorded)) {
    Write-Host '  note: the regenerated SRC/verification.json differs from the committed one; shipping the regenerated record'
} else {
    Write-Host '  proof record matches SRC/verification.json'
}

Step 'Building LeanCalc (build.py --release)'
Push-Location $Src
try {
    Invoke-Checked 'build.py' {
        & $Py -E -s -X utf8 SRC\build.py --toolchain $Lean --tk-bundle (Join-Path $Work 'tcltk') --interchange-prefix (Join-Path $Work 'interchange') --mingw-sysroot (Join-Path $Msys 'clang64') --release
    }
} finally { Pop-Location }

$Zip = Join-Path $Src 'dist\LeanCalc-windows-x86_64.zip'
Copy-Item $Zip $Out -Force
$Result = Join-Path $Out 'LeanCalc-windows-x86_64.zip'
$Hash = (Get-FileHash -Algorithm SHA256 -LiteralPath $Result).Hash.ToLower()
"$Hash  LeanCalc-windows-x86_64.zip" | Set-Content -Encoding ascii (Join-Path $Out 'LeanCalc-windows-x86_64.zip.sha256')
Step "Built $Result"
Write-Host "SHA-256 $Hash"
