# Independent build evidence
Lean 4.19.0. All 513 modules have fresh, locally generated .olean; no original compiled proof objects were used.
- logs/clean-build.log: initial clean pass, stopped at StationDepth due to old/current StationRows name collision.
- logs/clean-resume.log: after alias-only correction and dependency closure extension, reused only successfully freshly generated olean. Stopped at AFStageReady due to now-visible same-name Good.
- logs/clean-resume2.log: after explicit AFMain.Good qualification, good core build completed (494 modules, final verify successful).
- logs/clean-extra.log: R19 helper + R20 space/constructor + R14 machine proof added, 512 modules, fresh success.
- logs/AFComplete-check.log: final module combines exact result with upper time/logical space accounting, native success.
- FINAL-VERIFY.log: final 20 theorem axiom checks (standard only), exit 0.
The failed exploratory attempts are intentionally retained to make the collision diagnosis honest. They did not generate an accepted final module, and the repaired source was subsequently compiled. Source-only archive contains no cached module; REBUILD.ps1 on clean extraction is sufficient.
