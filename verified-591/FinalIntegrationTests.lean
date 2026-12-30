import FinalIntegrationLedger
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- none is the failed range test, some x is a reached element (including a break).
def probes {α : Type} (f : α → TraceFinal.Run Bool) : List α → List (Option α)
  | [] => [none]
  | x::xs => some x :: if (f x).2 then probes f xs else []

def emitTest {α : Type} (tag : String) (f : α → TraceFinal.Run Bool) (body : α → Code) :
    Option α → Code
  | none => notes [.test tag false]
  | some x => notes (.test tag true::(f x).1) ++ if (f x).2 then body x else []

theorem probe_eq {α : Type} (tag : String) (f : α → TraceFinal.Run Bool) (body : α → Code)
    (xs : List α) :
    (probes f xs).flatMap (emitTest tag f body)=loop tag f body xs ∧
    (probes f xs).length=(xs.takeWhile fun x => (f x).2).length+1 ∧
    ((probes f xs).filterMap id).Sublist xs ∧
    ((probes f xs).filterMap fun y => y.filter fun x => (f x).2)=
      xs.takeWhile fun x => (f x).2 := by
  induction xs with
  | nil => simp [probes,emitTest,loop]
  | cons x xs ih =>
    cases h : (f x).2 <;>
      simp [probes,emitTest,loop,h,ih,List.append_assoc,Option.filter]
    exact ih.2.2.2
#print axioms probe_eq

def passed {α : Type} (f : α → TraceFinal.Run Bool) (xs : List α) :=
  (probes f xs).filterMap fun y => y.filter fun x => (f x).2

def trialCharge (d : Grid) (a : ForwardTables) (M B : Nat) :=
  let A := outer d M B
  (probes A d.as).length+((passed A d.as).map fun k =>
    let t := inner d a M B k
    let tests := (probes t d.ls).length
    tests+tests+(passed t d.ls).length).sum

theorem trial_eq (d : Grid) {n M B : Nat} {rs : List Layer}
    (u : Located a n 1 rs) (w : M≤n) (c : d.c≤n) (bud : B≤infCost) :
    trialCharge d a M B=trialFee d M B rs := by
  have ok (t : Nat → TraceFinal.Run Bool) (xs : List Nat) :
      (probes t xs).length=(xs.takeWhile fun x => (t x).2).length+1 ∧
      passed t xs=xs.takeWhile fun x => (t x).2 := by
    have h := probe_eq "" t (fun _ => []) xs
    exact ⟨h.2.1,h.2.2.2⟩
  simp only [trialCharge,trialFee,ok,outer_val,inner_val,d.at_inner u w c bud]
#print axioms trial_eq

theorem grid_code (d : Grid) (a : ForwardTables) (M B : Nat) (need build : Log)
    (h : d.price+d.c≤B) :
    grid d a M B need build=
      notes [.calc "price+c" [d.price,d.c,d.price+d.c],.test ">budget" false] ++
      (notes (build++prefixOps "A" d.ready++prefixOps "L" d.locked) ++
       (probes (outer d M B) d.as).flatMap (emitTest "a<len(A)" (outer d M B) fun k =>
         (probes (inner d a M B k) d.ls).flatMap (emitTest "l<len(L)" (inner d a M B k)
           fun l => notes need ++ offer M (a.count holes 1) B (d.item k l)))) := by
  simp only [grid,if_neg (Nat.not_lt.mpr h),decide_eq_false (Nat.not_lt.mpr h),
    fun tag f body xs => (probe_eq (α:=Nat) tag f body xs).1]
#print axioms grid_code

theorem reached (d : Grid) {M B : Nat} {rs : List Layer} (safe : GridSafe a rs M d)
    (k : Nat) (mk : some k∈probes (outer d M B) d.as) :
    k∈d.as ∧
    (k<M → Index k (cppPrefix d.ready).length ∧
      Machine ((d.price:Int)+(cppPrefix d.ready)[k]?.getD 0+k+d.c)) ∧
    ∀ l, some l∈probes (inner d a M B k) d.ls → k+l<M →
      Index l (cppPrefix d.locked).length ∧ Machine (d.item k l).2 ∧
      (∀ c∈gateCells B 0 (d.item k l).1, c.valid a) ∧
      addr M M (2*d.c+d.need.toNat) k l<6*M*M := by
  have sub (f : Nat → TraceFinal.Run Bool) (xs : List Nat) (x : Nat)
      (m : some x∈probes f xs) : x∈xs :=
    (probe_eq "" f (fun _ => []) xs).2.2.1.subset (List.mem_filterMap.mpr ⟨_,m,rfl⟩)
  have me := sub _ _ _ mk
  obtain ⟨_,_,cost,low⟩ := safe.2.2.2 k me
  refine ⟨me,?_,?_⟩
  · intro _
    obtain ⟨idx,_,_⟩ := safe.1.2 k me
    exact ⟨idx,by unfold Machine; omega⟩
  intro l ml w
  have le := sub _ _ _ ml
  obtain ⟨idx,_,_⟩ := safe.2.1.2 l le
  obtain ⟨_,_,val,read⟩ := low l le
  refine ⟨idx,by unfold Machine; omega,?_,(read w).2.2⟩
  unfold gateCells
  split
  · exact (read w).1
  · simp
#print axioms reached
end P2775Temporal.Scan.FinalIntegration
