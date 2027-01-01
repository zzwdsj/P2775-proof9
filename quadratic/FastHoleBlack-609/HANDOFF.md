# R29 — parameterized exact result, source-level work and logical peak space

## Main theorem
AFParamComplete.result_time_space is accepted by native Lean 4.19.0 + Std, with ordinary kernel axioms only. For a legal exact rooted tree board (n≤1000, normalized robot bit=true), actual source layout, B=#initially occupied forward path vertices excluding s, H=#genuine initial holes excluding s, let U=(n+3)(min(B,H)+1). Then:
- resultSpec T W (AFParamTotal.answer G W L) (exact minimal cost, or no solution);
- AFParamTotal.wholeCharge G W L ≤ 350001799*U;
- AFParamComplete.peak G W L ≤ 217000000*U.

Root branch s=t is covered and returns zero. All three use literal same production cap and actual source model. No optimal-existence premise for infeasible input soundness.

## New native modules
AFParamPeakWrites: actual emitted inbox writes, including all infeasible/non-optimal finite states, at most 14528*n*C (from actual selected batches arrays and at most 16 callbacks/row, unique causal tickets).
AFParamPeakOrdinary: actual site calls and leading release calls with exact row count/dense rows, total columns and scratch ≤12,000,000(n+1)(C+1).
AFParamPeakTicket: actual cap-C schedule block span and inventory ≤C despite physical N threshold, source slice mass≤n, single shared row tape≤(C+1)(3n+4), exact parking sequence payload≤2C+2n.
AFParamPeakStage: every event kept length≤60(C+1)^2 (first event allowance), ordinary output and middle directory distinct keys ≤9(C+1)^2; two input copies, station output, curves and scratch≤5600(C+1)^2; final f including all pending inbox writes bounded.
AFParamPeakHigh: actual high selector calls (unique tickets, 39 request groups) scratch≤3,200,000(n+1)(C+1); per-active-block workspace≤120(n+3)(C+3).
AFParamPeakEntry: actual capped triangular grid row lengths, exact rank-window list length, prefix truncated list bound, real H/W column payload≤n strict descendants, and conservative entry workspace.
AFParamComplete: actual core, maxima, lead workspace, schedule block records, complete peak and result_time_space. All 30 new #print axioms lines standard only.

## Logical source allocation correspondence
See SPACE-MAP.md. The Lean bill counts logical data cells and conservative metadata, sums phase maxima and all possible pending writes/call scratch instead of relying on allocator release. It is not a theorem about physical memory bytes, vector reserved capacity, stack/code generation, a compiler proof, or the Lean evaluator's own memory. Source-level C++ correspondence of raw allocations and update instructions is documented, not verified against a C++ operational semantics. The coefficient is a conservative bound, not a benchmark.

## Independent source build
R28 independently extracted 602 transitive source imports for AFParamTotal. Original unified empty-cache compilation continued uninterrupted. New R29 modules are independently checked using only its fresh outputs and each other (see R28-CLEAN.log and R29-CLEAN.log in final package). Source-only 609-module rebuild uses MODULES.txt + REBUILD.ps1, no reliance on prior frozen binaries. Report 609/609 only if both logs actually complete. Original R23 FastHoleBlack.cpp SHA256 5E81D3070AEB20323371F00AFAD4A9ECB647FDE28ACD4DE8D699AC18D2B0A651; unchanged. 
Next: independent source-to-math review, remove unnecessary proof mechanisms where warranted, possibly turn parameter theorem into concise reusable research note. More ambitious genuinely subquadratic worst-case still open when both B and H linear. Do not submit or push.


FINAL VERIFIED: CLEAN 609/609. Source-only independent 602 from empty cache plus 7 newly recompiled solely from those fresh dependencies; 3627+30 named axiom checks; no error/sorryAx. Lean 4.19.0 + Std. AFParamComplete.result_time_space accepted.
