<# Offline proof build. Native Windows release is deliberately blocked, not silently reduced. #>
param([Parameter(Mandatory)] [string] $Deps, [Parameter(Mandatory)] [string] $Out, [string] $Work = 'C:\leancalc')
$ErrorActionPreference = 'Stop'; $ProgressPreference = 'SilentlyContinue'
$Pinned = [ordered]@{
    'lean-4.35.0-rc3-windows.zip' = '60dc217df401fda0878efd0d5fdead952e4c7459ecab6d02f8348d7bfa12cf97'
    'python-3.12.10-embed-amd64.zip' = '4acbed6dd1c744b0376e3b1cf57ce906f9dc9e95e68824584c8099a63025a3c3'
}
function Invoke-Checked([string] $What, [scriptblock] $Block) {
    $saved = $ErrorActionPreference; $ErrorActionPreference = 'Continue'
    try { & $Block } finally { $ErrorActionPreference = $saved }
    if ($LASTEXITCODE -ne 0) { throw "$What failed ($LASTEXITCODE)" }
}
$Source = Split-Path -Parent (Split-Path -Parent (Split-Path -Parent (Split-Path -Parent (Split-Path -Parent $MyInvocation.MyCommand.Path))))
$Deps = (Resolve-Path $Deps).Path
if (-not $env:SOURCE_DATE_EPOCH) { throw 'SOURCE_DATE_EPOCH must be set' }
# Never delete an arbitrary caller-selected directory or a source/dependency ancestor.
$Work = [IO.Path]::GetFullPath($Work).TrimEnd('\')
if ($Work -ne 'C:\leancalc') { throw 'Only the declared fixed work_dir C:\leancalc is allowed' }
foreach ($p in @($Source, $Deps, [IO.Path]::GetFullPath($Out))) {
    if ($p -eq $Work -or $p.StartsWith($Work + '\', [StringComparison]::OrdinalIgnoreCase)) { throw 'Work overlaps an input or output directory' }
}
$Files = @{}
foreach ($n in $Pinned.Keys) {
    $hits = @(Get-ChildItem -LiteralPath $Deps -Recurse -Depth 1 -File -Filter $n)
    if ($hits.Count -ne 1) { throw "Expected exactly one input $n" }
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath $hits[0].FullName).Hash.ToLower() -ne $Pinned[$n]) { throw "sha256 mismatch: $n" }
    $Files[$n] = $hits[0].FullName
}
if (Test-Path $Work) { Remove-Item -Recurse -Force $Work }
New-Item -ItemType Directory -Force "$Work\lean", "$Work\python" | Out-Null
$Tar = Join-Path $env:SystemRoot 'System32\tar.exe'
Invoke-Checked 'unpack Lean' { & $Tar -xf $Files['lean-4.35.0-rc3-windows.zip'] -C "$Work\lean" --strip-components=1 }
Invoke-Checked 'unpack Python' { & $Tar -xf $Files['python-3.12.10-embed-amd64.zip'] -C "$Work\python" }
robocopy $Source "$Work\src" /MIR /NFL /NDL /NJH /NJS /NP /XD .lake .git dist tmp output .lean-calc-build | Out-Null
if ($LASTEXITCODE -ge 8) { throw 'copy failed' }; $global:LASTEXITCODE = 0
$env:PATH = "$Work\lean\bin;$env:SystemRoot\System32;$env:SystemRoot"
$env:TZ = 'UTC'; $env:LC_ALL = 'C.UTF-8'; $env:PYTHONDONTWRITEBYTECODE = '1'
Remove-Item Env:LEAN_PATH, Env:LEAN_CC -ErrorAction SilentlyContinue
Invoke-Checked 'proof build and axiom audit' { & "$Work\python\python.exe" -E -s -X utf8 "$Work\src\SRC\TOOLS\packaging\check_build.py" }
throw 'BLOCKED: native startup, atomic save and PDF code require a Windows port. MSYS2 CLANG64 and C-library source builds must be added and tested with that port. No reduced or untested executable is packaged.'
