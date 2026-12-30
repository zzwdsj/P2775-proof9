import FinalIntegrationSpace
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

noncomputable section
def zeroed : Option Label := some (0,0)

def Projected (j : Job T W) (a : ForwardTables) (parent : Nat) (es : Log) :=
  let n := T.vertices.length
  let K := a.count targets 1
  let H := a.count holes 1
  let ds := order j a zeroed
  let ks := traceKeys j a
  es=flattenRounds (chunks j a zeroed ds) ∧ ds=roundsUsed j ∧
  (ks.filterMap (selected false))=j.adj.kept W.holes W.robot ∧
  (attemptsM j a).length=mTests j ∧ (attemptsM j a).flatMap issued=tickets j ∧
  ds.flatMap (sizes j a)=batches j ∧ ds.flatMap (retired j a)=trims j ∧
  (∀ d∈ds,
    let l := segments j a d
    let e := entries j.adj W.robot W.holes a d.2
    let r := j.attempt d.1 d.2
    bodyLog j a zeroed d=e.1++l.flatMap (expand a zeroed n K H)++
      (if bestCost r.2<infCost ∨ r.1=infCost then exits r else exits r++retryOps n r.1) ∧
    (∀ v∈l, checked a n K H v ∧ rate a n v=charge n v) ∧
    (∀ x∈(attemptsM j a).flatMap issued, AdjustedOK (atTicket j x) x ∧
      ∀ r z, pairCharge j a d.2 x r z=pairFee j d.2 x r z ∧
        ((firstGuard j x r z).2=true → (fitsTest (actualBins j x) r z).2=true →
          PaySafe (actualBins j x) (x.2.h-1) x.2.base r z ∧
          GridSafe a (rows T W.robot W.holes) (initWidth T W.robot W.holes) (observedGrid j x r z)))) ∧
  (∀ paths, (∀ i, KeptPath j (paths i)) →
    totalCharge j a parent ds paths=sourceCost j parent (bills ds paths) ∧
    totalCharge j a parent ds paths≤1441296000*(n*n)*n) ∧ Peak j a

theorem project (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (parent : Nat) : Projected j a parent (driver j a zeroed).1 := by
  have hd := driver_cut j u zeroed
  have m := visits_eq j u
  unfold Projected
  dsimp only [order]
  rw [hd.2]
  refine ⟨hd.1,rfl,(dispatched j u 0 0).2,m.1,m.2.1,?_,?_,?_,?_,peak j u⟩
  · rw [← (rounds_eq j).2.1]
    apply congrArg List.flatten
    exact List.map_congr_left fun _ h => (pass_projection j u zeroed h).2.1
  · apply congrArg List.flatten
    exact List.map_congr_left fun _ h => (pass_projection j u zeroed h).2.2.1
  · intro d mem
    have p := pass_projection j u zeroed mem
    have bud := stage_bound j mem
    refine ⟨p.1,?_,?_⟩
    · intro v mv
      refine ⟨(p.2.2.2.2 v mv).1,?_⟩
      unfold segments inputCalls at mv
      rw [entries_val,j.entry_at u bud,j.xor_entries] at mv
      exact rate_eq _ (j.cpp_at _) u bud _ v mv
    · intro x hx
      rw [m.2.1] at hx
      refine ⟨(ticket_eq j hx d.2).2,fun r z => ?_⟩
      have h := pair_projection j u hx bud r z
      exact ⟨h.1,fun g k => (h.2.2 g k).2.2.2.2.2⟩
  · intro paths c
    have h := global_projection j u zeroed parent paths c
    dsimp only [order] at h
    rw [hd.2] at h
    rw [total_eq j u]
    exact ⟨h.2.2.2.2.1,h.2.2.2.2.2.1⟩
#print axioms project

def Branch (b : Board I W) (es : Log) (v : Int) (out : String) :=
  let l := line I W
  let t := I.tables l W.holes
  if f : W.holes W.robot=true then
    if l.all W.holes then es=firstLog I W++[.output v out] ∧ v=↑(l.length-1 : Nat)
    else ∃ ne : W.robot≠I.t,
      let j := b.job f ne
      ∃ ds, es=firstLog I W++setup I l W.holes++ds++[.output v out] ∧
        Located t I.tree.vertices.length 1 (rows I.tree W.robot W.holes) ∧
        (backwards j t).map tick=setupTicks j ∧
        (backwards j t).flatMap (markOp W.holes)=
          (List.range (t.D+1)).reverse.flatMap (sideOps I l W.holes) ∧
        Projected j t I.n ds
  else es=[.read "h[s]" W.robot 0,.output (-1) "No solution!\n"] ∧ v= -1

theorem branch_eq (b : Board I W) {es : Log} {v : Int} {out : String}
    (run : Executes b zeroed es v out) : Branch b es v out := by
  unfold Branch
  dsimp only
  split
  · rename_i f
    cases h : (line I W).all W.holes with
    | true =>
      have eq := free_path b zeroed f (I.path_spec b.start) h
      simp only [if_true]
      refine ⟨?_,Option.some.inj (run.1.symm.trans eq.2)⟩
      rw [run.2.1,eq.1]
      simp only [firstLog,search,f,if_true,(dfs_eq ..).1,line,Bool.toNat_true]
    | false =>
      obtain ⟨ne,e,_⟩ := enter_job b zeroed f h
      have loc := I.located b.start (I.path_spec b.start) W.holes
      have back := backwards_eq b f ne
      simp only [Bool.false_eq_true,if_false]
      refine ⟨ne,_,?_,loc,back.1,back.2.1,project _ loc _⟩
      rw [run.2.1,e]; rfl
  · rename_i f
    have e := deterministic run (blocked b zeroed (Bool.eq_false_iff.mpr f))
    exact ⟨e.1,e.2.1⟩
#print axioms branch_eq

def Initial (I : InputTree) (W : World) :=
  initialCharge I W≤40*(I.n*I.n) ∧
  ∀ x y z : Walk, search I W=x++y++z →
    inputSlots I.adjacency+2*I.n+(lineVec (ticks x)).cap+(lineVec (ticks (x++y))).cap+
      10*(active (ticks (x++y))+1)+64≤1572*(I.n*I.n)

theorem integrated (b : Board I W) :
    ∃ es v out, Executes b zeroed es v out ∧
      (∀ l w s, Executes b zeroed l w s → l=es ∧ w=v ∧ s=out) ∧
      b.finalCode zeroed=some v ∧ v=returnCode b.numeric ∧
      out=(match b.numeric with
        | none => "No solution!\n"
        | some c => toString (c:Int) ++ "\n") ∧
      (∀ B, I.within W B ↔ ∃ c : Nat, v=(c:Int) ∧ c≤B) ∧
      (v= -1 ↔ ∀ B, ¬I.within W B) ∧
      Safety b ∧ Initial I W ∧ Branch b es v out := by
  obtain ⟨es,v,out,run,eq,val,printed,opt,no⟩ := refinement b zeroed
  have h := initial_projection b
  refine ⟨es,v,out,run,fun _ _ _ e => deterministic e run,eq,val,printed,opt,no,
    safety b,⟨h.2.1,?_⟩,branch_eq b run⟩
  intro x y z e
  have pos : 0<I.n := Nat.lt_of_le_of_lt (Nat.zero_le _) b.start
  exact Nat.le_trans (h.2.2 x y z e) (Nat.le_trans (overhead pos).2
    (Nat.mul_le_mul_right _ (by decide)))
#print axioms integrated
end
end P2775Temporal.Scan.FinalIntegration
