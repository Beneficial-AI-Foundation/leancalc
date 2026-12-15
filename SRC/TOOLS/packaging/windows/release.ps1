<#
.SYNOPSIS
  Offline Windows x86_64 release of LeanCalc from pinned inputs only.

.DESCRIPTION
  Every input is a file in -Deps (or one folder below it) whose SHA-256 is pinned here and in
  veriapps-build.toml: the Lean toolchain, Tcl/Tk, zlib, libxml2 and libarchive sources, MSYS2
  with the CLANG64 C toolchain, Python, and three test data files. Steps, all inside -Work,
  which is wiped first:
    1. check the inputs;
    2. unpack MSYS2 and install the pinned packages from local files; unpack Lean and Python;
    3. build Tcl/Tk (build_tcltk.sh) and static zlib, libxml2 and libarchive (c_libraries.sh);
    4. build_desktop.py: check the proofs and axioms, compile LeanCalc.exe, run the app's tests;
    5. pack LeanCalc-windows-x86_64.zip with sorted names and one fixed time.
  Tcl records its install directory in tcl90.dll, so use the same -Work to reproduce a
  build byte for byte.
#>
param([Parameter(Mandatory)] [string] $Deps, [Parameter(Mandatory)] [string] $Out, [string] $Work = 'C:\leancalc', [int] $Jobs = 4)
$ErrorActionPreference = 'Stop'; $ProgressPreference = 'SilentlyContinue'
# File name -> SHA-256. Keep in sync with veriapps-build.toml.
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
    'sampledata.ods' = '35b5d15e649c6c498210e6eb25db7f2ae5bf3d23fce811dfbd528414470dcaaf'
    'SubtotalsSampleFile.ods' = '05b7a755973d2894661838215404264c9809eb4c77c2ba532a426d2742c2b53e'
    'OpenDocument-v1.3-schema.rng' = '40bad03efdbb02825230d357da0aa6ac679934c5bf56c6281752c0c24d58e4e6'
}

function Step([string] $Message) { Write-Host "==> $Message" }
function Invoke-Checked([string] $What, [scriptblock] $Block) {
    # Programs may write progress to standard error; only their exit status counts.
    $saved = $ErrorActionPreference; $ErrorActionPreference = 'Continue'
    try { & $Block } finally { $ErrorActionPreference = $saved }
    if ($LASTEXITCODE -ne 0) { throw "$What failed ($LASTEXITCODE)" }
}
$Source = Split-Path -Parent (Split-Path -Parent (Split-Path -Parent (Split-Path -Parent (Split-Path -Parent $MyInvocation.MyCommand.Path))))
$Deps = (Resolve-Path $Deps).Path
if (-not $env:SOURCE_DATE_EPOCH) { throw 'SOURCE_DATE_EPOCH must be set' }
# Never delete an arbitrary caller-selected directory or a source/dependency ancestor.
$Work = [IO.Path]::GetFullPath($Work).TrimEnd('\')
if ((Split-Path -Leaf $Work) -ne 'leancalc') { throw 'The work directory is wiped, so its name must be leancalc' }
foreach ($p in @($Source, $Deps, [IO.Path]::GetFullPath($Out))) {
    if ($p -eq $Work -or $p.StartsWith($Work + '\', [StringComparison]::OrdinalIgnoreCase)) { throw 'Work overlaps an input or output directory' }
}

Step 'Checking the pinned inputs'
$Files = @{}
foreach ($n in $Pinned.Keys) {
    $hits = @(Get-ChildItem -LiteralPath $Deps -Recurse -Depth 1 -File -Filter $n)
    if ($hits.Count -lt 1) { throw "Missing input $n" }
    foreach ($hit in $hits) {
        if ((Get-FileHash -Algorithm SHA256 -LiteralPath $hit.FullName).Hash.ToLower() -ne $Pinned[$n]) { throw "sha256 mismatch: $($hit.FullName)" }
    }
    $Files[$n] = $hits[0].FullName
}
if (Test-Path $Work) { Remove-Item -Recurse -Force $Work }
$Inputs = "$Work\inputs"; $Pkgs = "$Work\pkgs"; $Msys = "$Work\msys64"; $Lean = "$Work\lean"; $Python = "$Work\python"; $Src = "$Work\src"
New-Item -ItemType Directory -Force $Inputs, $Pkgs, $Lean, $Python, $Out | Out-Null
foreach ($n in $Pinned.Keys) {
    if ($n -like '*.pkg.tar.zst') { Copy-Item -LiteralPath $Files[$n] $Pkgs }
    elseif ($n -notlike 'lean-*' -and $n -notlike 'python-*' -and $n -notlike 'msys2-*') { Copy-Item -LiteralPath $Files[$n] $Inputs }
}

Step 'Unpacking MSYS2, Lean and Python'
Invoke-Checked 'unpack MSYS2' { & $Files['msys2-base-x86_64-20261120.sfx.exe'] -y "-o$Work" | Out-Null }
$Tar = Join-Path $env:SystemRoot 'System32\tar.exe'   # Windows' own tar, not MSYS2's
Invoke-Checked 'unpack Lean' { & $Tar -xf $Files['lean-4.35.0-rc3-windows.zip'] -C $Lean --strip-components=1 }
Invoke-Checked 'unpack Python' { & $Tar -xf $Files['python-3.12.10-embed-amd64.zip'] -C $Python }
robocopy $Source $Src /MIR /NFL /NDL /NJH /NJS /NP /XD .lake .git dist tmp output .lean-calc-build | Out-Null
if ($LASTEXITCODE -ge 8) { throw 'copy failed' }; $global:LASTEXITCODE = 0

$env:MSYSTEM = 'CLANG64'; $env:CHERE_INVOKING = '1'; $env:MSYS2_PATH_TYPE = 'strict'
$env:TZ = 'UTC'; $env:LC_ALL = 'C.UTF-8'; $env:PYTHONDONTWRITEBYTECODE = '1'
Remove-Item Env:LEAN_PATH, Env:LEAN_CC, Env:CC, Env:CFLAGS, Env:CPPFLAGS, Env:LDFLAGS, Env:TCL_LIBRARY, Env:TK_LIBRARY -ErrorAction SilentlyContinue
$System = "$env:SystemRoot\System32;$env:SystemRoot"
$env:PATH = "$Msys\clang64\bin;$Msys\usr\bin;$System"
$Bash = "$Msys\usr\bin\bash.exe"
function Invoke-Msys([string] $What, [string] $Command) {
    Invoke-Checked $What { & $Bash --noprofile --norc -c "set -euo pipefail; W=`$(cygpath -u '$Work'); P=`"`$W/src/SRC/TOOLS/packaging`"; $Command" }
}
# Local package files only; the base image's package lists are not used.
Invoke-Msys 'install the C toolchain' 'rm -f /var/lib/pacman/sync/*.db*; pacman -U --noconfirm --noprogressbar "$W"/pkgs/*.pkg.tar.zst > "$W/pacman.log" 2>&1 || { tail -n 60 "$W/pacman.log"; exit 1; }; clang --version | head -1'

Step 'Building Tcl/Tk 9.0.4'
Invoke-Msys 'build Tcl/Tk' "JOBS=$Jobs bash `"`$P/windows/build_tcltk.sh`" `"`$W/inputs/tcl9.0.4-src.tar.gz`" `"`$W/inputs/tk9.0.4-src.tar.gz`" `"`$W`" > `"`$W/tcltk.log`" 2>&1 || { tail -n 60 `"`$W/tcltk.log`"; exit 1; }"
Step 'Building zlib, libxml2 and libarchive'
Invoke-Msys 'build the C libraries' "CC=clang JOBS=$Jobs sh `"`$P/c_libraries.sh`" `"`$W/inputs`" `"`$W/c-sources`" `"`$W/c-libraries`" > `"`$W/c-libraries.log`" 2>&1 || { tail -n 60 `"`$W/c-libraries.log`"; exit 1; }"

Step 'Checking the proofs, building and testing LeanCalc'
$env:PATH = "$Lean\bin;$System"
$Py = "$Python\python.exe"
Invoke-Checked 'build_desktop.py' { & $Py -E -s -X utf8 "$Src\SRC\TOOLS\packaging\build_desktop.py" windows $Lean $Inputs $Work "$Msys\clang64" }
$Zip = Join-Path $Out 'LeanCalc-windows-x86_64.zip'
Invoke-Checked 'pack' { & $Py -E -s -X utf8 "$Src\SRC\TOOLS\packaging\pack_zip.py" "$Work\dist\LeanCalc" $Zip }
Write-Host "$((Get-FileHash -Algorithm SHA256 -LiteralPath $Zip).Hash.ToLower())  LeanCalc-windows-x86_64.zip"
