$ErrorActionPreference='Stop'
Set-Location $PSScriptRoot
$leanVersion = lean --version
if ($leanVersion -notmatch '4\.19\.0') { throw "Expected Lean 4.19.0: $leanVersion" }
$fresh = Join-Path $PSScriptRoot ('fresh-' + (Get-Date -Format 'yyyyMMdd-HHmmss'))
New-Item -ItemType Directory $fresh | Out-Null
$env:LEAN_PATH=$fresh
foreach ($m in Get-Content MODULES.txt) {
  $rel = $m.Replace('.', [IO.Path]::DirectorySeparatorChar)
  $src = Join-Path 'src' ($rel + '.lean')
  $out = Join-Path $fresh ($rel + '.olean')
  $folder=Split-Path -Parent $out
  New-Item -ItemType Directory $folder -Force | Out-Null
  Write-Host "Building $m"
  Push-Location src
  try { & lean -o $out ($rel+'.lean'); if ($LASTEXITCODE -ne 0) {throw "Compile failed: $m"} } finally {Pop-Location}
}
& lean VERIFY.lean
if ($LASTEXITCODE -ne 0) { throw 'Final verification failed' }
