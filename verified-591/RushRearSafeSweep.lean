import RushRearSafeRun
namespace P2775Temporal.Scan.FinalIntegration.RushRearSafe
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

inductive SweepOp (M : Nat) : Op → Prop where
  | test (s t) : SweepOp M (.test s t)
  | read {i x : Nat} : Index i (6*M*M) → x≤infCost → SweepOp M (.read "init" i x)
  | arg {t : EntryState} {x : Nat} : InBox M t → x<infCost → SweepOp M (.arg "cur" (t,x))
  | push {n : Nat} : n<6*M*M → SweepOp M (.vector "cur" (.push n))

theorem sweep_ops {M n : Nat} {v : Nat → Nat} {ts : List EntryState}
    (hi : M≤999) (ok : ∀ i, v i≤infCost) (cap : n+ts.length≤6*M*M)
    (box : ∀ t∈ts, InBox M t) :
    Covers (SweepOp M) (TraceFinal.sweep M v ts n).1 := by
  induction ts generalizing n with
  | nil => exact cons.mpr ⟨.test ..,nil⟩
  | cons t ts ih =>
    rw [List.length_cons] at cap
    have bound := Nat.mul_le_mul (show 6*M≤5994 by omega) hi
    have h := box t (.head _)
    have ix := P2775Temporal.Scan.init_slots h
    have tail := fun x m => box x (List.Mem.tail t m)
    have rd : SweepOp M (.read "init" (initId M t) (v (initId M t))) :=
      .read (by unfold Index; omega) (ok _)
    rw [TraceFinal.sweep]
    dsimp only
    split
    · rename_i lt
      exact cat.mpr ⟨cat.mpr ⟨cons.mpr ⟨rd,cons.mpr ⟨.test ..,nil⟩⟩,
        cons.mpr ⟨.arg h lt,cons.mpr ⟨.push (by omega),nil⟩⟩⟩,ih (by omega) tail⟩
    · exact cat.mpr ⟨cons.mpr ⟨rd,cons.mpr ⟨.test ..,nil⟩⟩,ih (by omega) tail⟩

theorem after_issue (M : Nat) (c : Code) (hi : M≤999) :
    let v := (issue M c (fun _ => infCost)).2
    (∀ i, v i≤infCost) ∧ Covers (SweepOp M) (TraceFinal.sweep M v (initStates M) 0).1 := by
  intro v
  have ok (i : Nat) : v i≤infCost := by
    unfold v
    rw [issue_val]
    exact (fill_le ..).mpr (.inl (Nat.le_refl _))
  refine ⟨ok,sweep_ops hi ok ?_ (fun _ m => init_scan.mp m)⟩
  have len {α β : Type} (l : List α) (f : α → List β) (k : Nat)
      (all : ∀ x, (f x).length=k) : (l.flatMap f).length=l.length*k := by
    induction l with
    | nil => simp
    | cons x xs ih => rw [List.flatMap_cons,List.length_append,all,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  unfold initStates
  rw [len _ _ (M*M) (fun j => len _ _ M (fun _ => by simp) |>.trans (by simp)),
    List.length_range,Nat.zero_add,Nat.mul_assoc]
  exact Nat.le_refl _

theorem entry_sweep (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (hd : a.D<1000) {d : StageData} (md : d∈roundsUsed j) :
    let M := entryWidth j a
    let c := (sections j a M d.2).flatMap (eraseSection j a M d.2)
    let v := (issue M c (fun _ => infCost)).2
    let tail := (TraceFinal.sweep M v (initStates M) 0).1
    Covers (SweepOp M) tail ∧ ∃ p q, bodyLog j a zeroed d=p++tail++q := by
  intro M c v tail
  have hi : M≤999 := by
    have e : M=initWidth T W.robot W.holes := (pass_safe j u hd md).1
    have := (capacity_totals j.vs j.va).1
    have := j.hi
    rw [e]; unfold initWidth; omega
  obtain ⟨h,_,eq⟩ := (section_order j u d.2).2
  refine ⟨(after_issue M c hi).2,?_⟩
  rw [(pass_projection j u zeroed md).1,eq]
  have cut (p x y z : Log) : ∃ l r, p++tail++x++y++z=l++tail++r :=
    ⟨p,x++y++z,by simp only [List.append_assoc]⟩
  exact cut _ _ _ _

#print axioms sweep_ops
#print axioms after_issue
#print axioms entry_sweep
end P2775Temporal.Scan.FinalIntegration.RushRearSafe
