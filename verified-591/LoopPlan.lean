import LiveCapacity
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

inductive LoopPlan : List Layer → Type where
  | last {r} : r.terminal=true → LoopPlan [r]
  | station {r rs} : Station r → r.canStop≤1 → LoopPlan rs → LoopPlan (r::rs)
  | chain {cs rs} : cs≠[] → (∀ r∈cs, Plain r) → Boundary rs → LoopPlan rs →
      LoopPlan (cs++rs)

def LoopPlan.prepend {r : Layer} {rs : List Layer} (p : Plain r) (q : LoopPlan rs) :
    LoopPlan (r::rs) :=
  match q with
  | .last h => .chain (cs:=[r]) (by simp) (by simpa using p) (.inr ⟨_,rfl,h⟩) (.last h)
  | .station g b t => .chain (cs:=[r]) (by simp) (by simpa using p)
      (.inl ⟨_,_,rfl,g⟩) (.station g b t)
  | .chain (cs:=cs) ne pl bd t => .chain (cs:=r::cs) (by simp)
      (by simpa using And.intro p pl) bd t

theorem interior_plain {A : Holes} {i : Nat} (va : ValidHoles T.cutTree A)
    (lt : i<T.dep s) (no : ¬0<branchCount T s i) : Plain (row T s A i) := by
  have empty : sideHoles T s A i=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x m
    obtain ⟨h,e,v⟩ := ((side_index va s i).mem x).mp m
    exact no (List.countP_pos_iff.mpr ⟨x,va _ h,decide_eq_true ⟨e,v⟩⟩)
  simp [Plain,row,empty,no,Nat.ne_of_lt lt]
#print axioms interior_plain

def buildPlan {A : Holes} (va : ValidHoles T.cutTree A) (s i : Nat) :
    (d : Nat) → i+d=T.dep s → LoopPlan ((List.range' i (d+1)).map (row T s A))
  | 0,e => by
    simp only [List.range'_succ,List.range'_zero,List.map_cons,List.map_nil]
    exact .last (by simp [row]; omega)
  | d+1,e => by
    rw [List.range'_succ,List.map_cons]
    have lt : i<T.dep s := by omega
    let rest := buildPlan va s (i+1) d (by omega)
    by_cases h : 0<branchCount T s i
    · exact .station (by simp [Station,row,h,lt,Nat.ne_of_lt lt]) (by simp [row,h,lt]) rest
    · exact .prepend (interior_plain va lt h) rest

def treePlan {A : Holes} (va : ValidHoles T.cutTree A) (vs : T.valid s) (ns : s≠T.root) :
    LoopPlan (rows T s A) := by
  unfold rows
  rw [T.depth_step s vs ns]
  exact buildPlan va s 1 (T.dep (T.par s)) (by have := T.depth_step s vs ns; omega)
theorem plan_exists {A : Holes} (va : ValidHoles T.cutTree A) (vs : T.valid s) (ns : s≠T.root) :
    Nonempty (LoopPlan (rows T s A)) := ⟨treePlan va vs ns⟩
#print axioms plan_exists
end Scan
end P2775Temporal
