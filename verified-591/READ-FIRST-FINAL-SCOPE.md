# P2775 proof9 — final verified mathematical model and source audit, 2026-12-30

## Read first

- 591 declared Lean modules, 2327 unique standard-axiom reports. All new modules independently recompiled against an unchanged, previously verified baseline, combined import and all 86 new axiom reports passed. This is incremental verification, not a fresh compilation of all 591 modules in one run.
- Primary theorem: `DotFinalObservedWitness.lean`, `P2775Temporal.Scan.FinalIntegration.verified_final_observed_witness`. It integrates exact minimum total cost / infeasibility of the underlying mathematical robot-motion problem, the modeled program result, safety, owned/lifetime accounting, cost bound at most a fixed constant times n^3, and the corrected trace projection, all on the same modeled execution. The mathematical space accounting is O(n^2). It supplies a concrete mathematical library witness rather than requiring an empty or uninhabited premise.
- Additional library contracts: `LastContractsStd.lean`, `LastContractsBridge.lean`. The external session ended at its service call limit; both final sources were independently salvaged with small Lean elaboration fixes in a separate directory, then compiled and jointly imported. The final manifest includes the successfully verified copies.
- The exact source files are frozen by SHA256. `FriendInitialized.cpp` only changes the original source by initializing the 9-element Label buffer. Keep this candidate rather than the uninitialized original when compiling for tests.
- The Coverage audit matches 428 physical lines / 377 active lines at 123 regions. `branch-Coverage/BRANCH-HANDOFF.md` documents an actual coverage gap: line 342 reads line[i]. `AuditSetupObserver.lean` explicitly models that read before every reverse-loop iteration, proves index bounds and value, and erases to exactly the same modeled execution.
- Scope limit: This is a Lean-verified exact algorithm and source-oriented mathematical execution under valid input and normal library-operation contracts. It is **not** an executable ISO C++ semantics, a proof of actual GCC/STL binaries, exception/allocation behavior, or a mechanized proof that every implicit C++ expression is represented. Some source regions remain compressed (firstLog/setup/entries); the line-342 repair addresses the specific demonstrated gap only. Source-to-model translation and normal STL semantics are trusted/audited, not asserted to be mechanically verified by Lean. No official Luogu AC is asserted.

## Reproduce

Install Lean 4.19.0 with Std. Extract the archive into an independent directory. From PowerShell in it:

```powershell
$env:LEAN_PATH = (Get-Location).Path
foreach ($m in Get-Content MODULES.txt) {
    if ($m.Trim()) {
        lean -o "$m.olean" "$m.lean"
        if ($LASTEXITCODE -ne 0) { throw "Failed: $m" }
    }
}
```

`dot-reports-final.json` is the cumulative unique report record; `dot-sources-final.sha256` is the exact 591-module source manifest. `DotLast574Joint.log` is the final combined check. The archive excludes compiled artifacts. Four historical .lean diagnostic files outside MODULES.txt are excluded to make the source inventory unambiguous. Audit scripts that refer to a previous directory are historical evidence; the Lean module manifest is the canonical reproducible build.

## SHA256 of frozen C++ files
- `FriendInitialized.cpp`: `89655edc36323ca6d7c15bcd9c68658bd281ec320d4c9ffc839f4a1ca7f4d38c`
- `P2775-proof9-fast.cpp`: `93dd44374580e2b48325c6b2c6f78fa9ceda0f3b63be82e8236aff8149273967`
