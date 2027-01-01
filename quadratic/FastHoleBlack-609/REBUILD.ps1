$ErrorActionPreference = 'Stop'
$root = $PSScriptRoot
$src = Join-Path $root 'src'
$out = Join-Path $root ('fresh-' + [DateTime]::Now.ToString('yyyyMMdd-HHmmss'))
New-Item $out -ItemType Directory | Out-Null
$env:LEAN_PATH = $out
$mods = @(Get-Content (Join-Path $root 'MODULES.txt'))
$i = 0
Push-Location $src
try {
 foreach($m in $mods) {
  $i++
  "BUILD $i/$($mods.Count) $m"
  & lean +leanprover/lean4:v4.19.0 -o (Join-Path $out "$m.olean") "$m.lean"
  if($LASTEXITCODE -ne 0) { throw "FAILED $m" }
  "PASS $i $m"
 }
 "CLEAN $i/$i"
} finally { Pop-Location }

