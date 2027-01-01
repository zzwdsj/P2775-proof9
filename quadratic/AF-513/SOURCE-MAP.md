# AF R14 machine-range / fixed C++ correspondence audit
Scope: exact AF.cpp 25573 B, SHA256 F6967717AD52B6FF8346531E76C4A789E08F44B64FBE072E7AF380ABE93D1421, defaults direct=7 and prune=true. The Lean theorem is an abstract source-level mathematically exact event implementation, not a C++ compiler/allocator semantics theorem. Input hypothesis: valid finite tree, symmetric duplicate-free adjacency, contiguous raw IDs in [0,n), n≤1000, h∈{0,1}, source robot interpreted separately; parse success and sufficient memory assumed. Mathematical source A s=true is the convention for the source before robot removal. Malformed input, multiple Solver instances using the globals, external changes to AF.cpp, undefined compiler extensions, allocator failure, and arbitrary byte input are not in theorem.

## New machine results, native Lean 4.19.0
- AFMachineAudit: signed I32/I64, directory id index and stride, trim index, 9-slot category, packed row/curve count, SMAWK row-step arithmetic, slope extension and diff/tolerance range, global ledger counter.
- AFMachineSource: label_safe; source_kept_labels_safe/source_final_labels_safe from *actual* exactSourceEvents/final, all CostRange, capacities and indices. source_kept_size_int from B1 exact stage-size theorem.
- AFMachineNumeric: conservative int32 arithmetic of tri predivision product; station exact temporaries; chain Heights area and chain fee, recovery, ordinary score, schedule, parking, radix/counting sort. These local lemmas isolate corresponding concrete expressions; their geometric bounds supplied by source contracts.
- AFMachineHigh: actual prefix tape G/W/U magnitude over every valid index, virtual quota, exact/low/virtual request u≤1032, H from source mass; every arbitrary high matrix probe has range [-10^8, 1.4·10^16], even if it is deliberately infeasible.
- AFMachineActual: source_column_bound/source_base_nonempty; actual_high_value_safe discharges all source conditions from real tree layout, active ticket, real callback row and real sorted column, not just selected/legal column.
- AFMachineOrdinary: debt/extra/release actual generated curve-safe contracts, probe_word also verifies clamp index, int32 pre-addition c+prefix[z], int arguments, I64 complete score, same conservative interval; actual debt/extra nonempty-group domain proof.
- AFMachineSite: source_site_curves_machine for ALL real event station/extra/corridor batches including invalid extension cells; source costs, shape, true curve builders and partition.
- AFMachineLead: source_lead_curves_machine for actual pre-station corridor and all probes.
All final #print axioms standard only; no sorry/admit/custom axioms.

## Fixed AF.cpp operation map (reviewed by source line)
| C++ line region | Verified exact mathematical correspondences and local arithmetic/safety |
|---|---|
| 21–126 minima/selectRows | Pirten Round2 SMAWK/stack/fill/interpolate/deque/paint exact selection and 37r+25c probes (rows/calls only), Bridge.dispatch_ok and selector ties; AFMachineAudit.selector_step_range and actual source matrix safety; first nonempty dimensions/last candidate ensured by certified rectangles; raw C++ stack/array loop simulation not formalized. |
| 128–152 merged/price/Row::build/project/recover | Rows.finished/represents/U_word, Bridge.projected/gap/fee_identity; actual row rank and true arrays source, exact input/virtual quota, d/H/m constraints; prefix tape indices; all score probes before valid filtering incl invalid extension; row recover int expression numeric bound. |
| 154–185 Parking | actual cuts/geometry + AFParkingTrajectory, AFParkingArrays, AFSourceExactPark; exact seq/need/last and Permitted inverse, bounds; no array access when r=0 due conditional, if r≥1 then positive bound and allowed check; strictly increasing sequence until last; parking_temp fee and p updates. |
| 190–350 root/order/entrance/triangular E | actual tree adjacency; exact old entry model, source E grid shape/key bounds, base_write_inf/carry_write_safe/entry_n_bound, finite sentinel margin, monotone pointer and sorted carry price; independent known physical proof L/R/q/row indices, count-sort range; n≤1000 => entryN≤1003, triangle safe. |
| 352–362 readBoard | valid input parser contract; no raw C++ parser formalization. |
| 365–390 Directory | AFDirectory compress_station/terminal/after_station iff, actual slot/label cap, category/ids/trim, count bounds. |
| 393–419 radix/Heights | actual radix stable sorting and packed group matches; key shift bounded by actual curves; range indexing; Heights area, prefix heights and integer intermediates. |
| 438–483 construct units/entrance | AFSourceLayout.actual_layout, source row/slice fields, exact constructor source geometry; B1 rootSetup/preRunCharge incl adjacency and Directory zero fill; actual initial seeds and leading corridor; constructor and graph input are source-level abstraction, not machine-step semantics. |
| 485–521 store/batch | cap filters/Directory; exactOrdinaryRule equals AFSparse actual selector, genuine curve generation and price extension domain; actual ordinary batch probe safety even on out-of-range penalized candidates. |
| 523–596 station/chain/finish | exactStationDo, ordinary local sound/completeness and preservation, chain closed-form/stock/debt lazy release, actual unitDo; AFActualFinish/AFOutputSpec for terminal and physical no-solution/min. |
| 599–640 schedule/trim | true plan/scale/boundary ownership/threshold/next block, source keep and trim exact, directory trim indices, monotone B loop and integer bounds. |
| 643–727 makeRows/segment | real source slice/row rank/prefix/parking; local actual ticket contracts; exact/virtual high callback soundness and coverage; active columns safe and nonempty; actual numeric high matrix and selector indices, physical real costs, true future inbox writes. |
| 729–772 propagate/run | true exactSourceEvents, actual source tickets, ordinary/segment progression and physical Ready/Real global induction, actual final list; theorem exact result and event bill. |
| main stdout | modeledAnswer returns -1 iff no physical solution, nonnegative exact optimum otherwise; C++ text conversion "No solution!" obvious translation, not formal stream semantics. |

## B1 R20 independent additions
source_causal_total_writes≤14528 n² (actual writes including multiplicity), coreSpace≤119000(n+3)², source stage workspace≤936(n+1)², selector scratch account and segment row/parking tape space. These are logical allocated-element/word overestimates, not observed memory or allocator semantics. The 50000000(n+3)² event ledger plus preRunCharge≤137(n+3)² covers constructor and root early branch (whole_model_charge_with_constructor ≤50000137(n+3)²).

Remaining strict machine semantics: raw C++ per-operation pointer/index execution, std::vector allocation/exception behavior, parser and compiler correctness, and modeling actual byte capacities as opposed to logical sizes. We do not claim these. No theorem assumption silently asserts correctness of optimized high/ordinary transitions; those are discharged by prior source/physical contracts.

