# LastCover handoff

## Result

Partial source refinement. The integrated positive theorem is `LastCover.verified` in `LastCoverWhole.lean`. It constructs an execution for each Board, with no event coverage premise. `LastCover.setup_gap` in `LastCoverGap.lean` locates a missing source read on the nontrivial branch. Import LastCoverGap for both. All new declarations use `P2775Temporal.Scan.FinalIntegration.LastCover`.

```lean
theorem verified (b : Board I W) :
    ∃ es v out, Executes b zeroed es v out ∧ view (film b v out)=es ∧
      AllParts b es v out ∧ FinalRushExpr.Whole b es ∧ FinalRushExpr.ByPosition b es ∧
      FinalRushExpr.EveryRound b es v out ∧ FileSafe b es v out ∧ Safety b ∧
      b.finalCode zeroed=some v ∧ v=returnCode b.numeric ∧
      (∀ B, I.within W B ↔ ∃ c : Nat, v=(c:Int) ∧ c≤B) ∧ (v= -1 ↔ ∀ B, ¬I.within W B)

theorem setup_gap (b : Board I W) {es v out} (run : Executes b zeroed es v out)
    (f : W.holes W.robot=true) (bad : (line I W).all W.holes=false) :
    let l := line I W
    let D := (tab I W).D
    let u := listLine l D
    let block := sideOps I l W.holes D
    Index D l.length ∧ Index u I.n ∧ l[D]?=some u ∧
    (∃ suffix : Log, es=firstLog I W++
      [.vector "side" (.make (D+1)),.vector "tasks" (.make (D+2)),
       .vector "holes" (.make (D+2))]++block++suffix) ∧
    Op.read "line" D u ∉ block ∧ extra (keep block)=[]
```

### One missing source event

At FriendInitialized.cpp line 342, iteration i = D of the reverse loop at 341, evaluating the range g[line[i]] reads line[D] once before examining the adjacency list, including when the range has no elements. The proof locates the exact compressed block immediately after firstLog and the three vector constructions. It proves the lookup value and both index bounds, plus absence of a matching explicit Op.read in that block, even inside nested collect. The block is copied by prepSrc with keep, so it contributes no source-only observation either. A read in another iteration cannot witness this occurrence. This is an observation gap, with no evidence of an unsafe access or a wrong answer. It is one atomic example, with no claim of uniqueness.

### What the positive theorem checks

The finite source map uses a line number in Fin 429, a Kind and ordered integer operands. Each observer is generated from the local control inputs. Source-only observations are left summands. The right summands are Instr before interpretation or Op after interpretation. view erases the former. Erasure alone would allow arbitrary extra events. The stronger local equations below give the actual control and state connections. There is no theorem that every operand in every extra observation has the correct source value.

| Source lines | Construction and checked interface |
| --- | --- |
| 14–19, 129–146 | prefixSrc, emitSrc, drainSrc, advanceSrc project to their original logs. cap_cut threads replayCapacity through each prefix so reserveIf expands using the preceding capacity. |
| 59–83 | rowSrc executes both searches, short-circuited discard conditions, in-place compaction, descending shift and insertion. row_value equates the result, including failure, to Phys.add for every input. |
| 114–127 | lowerArgs, gateArgs, pushSrc, saveSrc add branch operands, where and constructor detail. guard_skip proves absence of lower traffic at infinite budget. execute_view preserves both log and resulting live state. store_cut computes the state at any particular store from the preceding commits. |
| 244–292 | station_projection recovers stationCode, station_calls recovers ordered cppStation, y_break records the terminating jump, count_spec characterizes even empty signed ranges. station_run includes prefix and advance. final_view handles terminal iterations. |
| 294–333 | y_view preserves failure before save and the second gate on success. modes_view and chain_view carry the matching cache and row states across requests. |
| 363–405 | front_view, pass_view, source_view and cap_view compose the repeated blocks. parts uses two cuts, in roundsUsed and segments, and derives the actual enriched prefix and suffix, Slice, Control, PartSafe, LayerRun and successful rowSrc results with SlotUpdate for every add in the projected part. |
| 415–426 | inputArgs and finalSrc add per-case observations. Input validity, extraction and lifetime results already available through FileSafe are retained. |

The theorem uses the existing Board, zeroed Row version, full false, ROBOT_TEST absent, assertion at line 80 enabled, representable machine types, valid token input, sufficient stack and successful allocations and I/O. The normal-operation model uses value-preserving vector access, copy, mutation, reserve and resize under the baseline capacity contract, sorting as ordered permutation, unique-key set insertion by tuple order, and the modeled short-circuit all_of traversal. Library internals and exceptions are outside the model. No additional language or library witness asserts that all events were observed.

Coverage is incomplete. In particular, firstLog, setup and the entries region inside startRound reuse compressed logs. Some source expressions and implicit lifetime operations remain grouped. The station and corridor observers also use existing Layer and Part abstractions, for example the normalized stop flag and the index-free Part.stop. A whole-run equality after erasure does not establish the converse source completeness property. No parser, compiler, runtime memory or acceptance claim is made.

## Checks

Use the original working directory, set LEAN_PATH to a single dot, and compile each file listed in BRANCH-DELTA.txt in order with Lean 4.19.0 and `-o LastCoverName.olean`, redirecting combined output to the matching .log. Then run `python -B -X utf8 LastCoverAudit.py`. The baseline is imported via DotFinal541Combined without rebuilding. LastCoverCheckpoint.log records the earlier three-module checkpoint. LastCoverAudit.log records the completed branch check. The original 574 sources are checked against dot-sources-final.sha256. The 2241 reports are historical.

LastCoverSites.tsv is the byte copy of P2775-502-Rush-Contracts-20261230/SOURCE-SITES-BASE.tsv. The audit checks all 428 stripped texts, line numbers, preprocessor activity, semicolon, bracket and short-circuit counts. There are 377 active lines across 123 region labels. Region names and lexical counts are audit annotations only. They count delimiters in declarations, captures and for headers and cannot attest to runtime branches, repetitions, operand completeness or implicit destruction.

The exact source declarations of all additional theorems are collected in LastCoverInterfaces.md. The per-module logs contain each #print axioms report.
