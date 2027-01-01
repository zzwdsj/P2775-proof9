import LoopPlan
namespace P2775Temporal
namespace Scan
def lastM (r : Layer) (t : EntryState) : Int :=
  1-t.a-t.b-own r t (lastPick t 0)

def lastFee (r : Layer) (t : EntryState) (m : Nat) :=
  (r.side.take (m+ds r (lastPick t m))).sum+t.need.toNat*(r.idx-1)

def terminalCosts (r : Layer) (t : EntryState) : List Nat :=
  let m := lastM r t
  if t.l=0 ∧ t.a≤1 ∧ 0≤m ∧ m.toNat+ds r (lastPick t m.toNat)≤r.side.length
    then [lastFee r t m.toNat] else []

theorem terminal_spec (r : Layer) (t : EntryState) (v : Nat) :
    v∈terminalCosts r t ↔ Finish r t v := by
  unfold terminalCosts
  dsimp only
  constructor
  · split
    · rename_i h
      intro m
      exact ⟨h.1,h.2.1,_,Int.toNat_of_nonneg h.2.2.1,h.2.2.2,List.mem_singleton.mp m⟩
    · simp
  · rintro ⟨l,a,m,e,h,rfl⟩
    change (m:Int)=lastM r t at e
    rw [← e,Int.toNat_ofNat,if_pos ⟨l,a,by omega,h⟩]
    exact .head _
#print axioms terminal_spec

def endCalls (L : Calls) (B : Nat) (r : Layer) :=
  L.flatMap fun (t,c) => ((terminalCosts r t).map (c+·)).filter (· ≤ B)

def answers (l : List Nat) (n : Nat) := ∃ v∈l, v≤n

theorem answers_spec (L : Calls) (B : Nat) (r : Layer) :
    answers (endCalls L B r) =
    (fun n => ∃ t c m, pricesOf L t c ∧ Finish r t m ∧ c+m≤B ∧ c+m≤n) := by
  funext n
  apply propext
  simp only [answers,endCalls,List.mem_flatMap,List.mem_filter,List.mem_map,
    decide_eq_true_eq,terminal_spec,pricesOf]
  constructor
  · rintro ⟨v,⟨⟨t,c⟩,a,⟨m,h,rfl⟩,w⟩,le⟩
    exact ⟨t,c,m,a,h,w,le⟩
  · rintro ⟨t,c,m,a,h,w,le⟩
    exact ⟨c+m,⟨(t,c),a,⟨m,h,rfl⟩,w⟩,le⟩
#print axioms answers_spec
end Scan
end P2775Temporal
