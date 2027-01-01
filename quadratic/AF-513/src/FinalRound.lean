import InfinityRun
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

variable {W : World} {n B : Nat} {rs : List Layer} {t : EntryState}

def bestCost (l : List Nat) := l.foldl min infCost

theorem best_iff (l : List Nat) (h : n<infCost) : bestCost l≤n ↔ answers l n := by
  suffices ∀ b, l.foldl min b≤n ↔ b≤n ∨ answers l n by
    simpa [bestCost,Nat.not_le_of_lt h] using this infCost
  clear h
  induction l with
  | nil => simp [answers]
  | cons x l ih =>
    intro b
    rw [List.foldl_cons,ih]
    simp only [answers,List.mem_cons]
    constructor
    · rintro (m|⟨v,a,e⟩)
      · by_cases le : b≤n
        · exact .inl le
        exact .inr ⟨x,.inl rfl,by omega⟩
      exact .inr ⟨v,.inr a,e⟩
    · rintro (e|⟨v,(rfl|m),le⟩)
      · exact .inl (by omega)
      · exact .inl (by omega)
      exact .inr ⟨v,m,le⟩
#print axioms best_iff

def Optimal (T : RootedTree) (W : World) (answer : Option Nat) :=
  ∀ n, SolvesWithin T W n ↔ ∃ cost, answer=some cost ∧ cost≤n

def resultOf (d : Nat) (l : List Nat) :=
  if bestCost l<infCost then some (bestCost l+d) else none

theorem final_round (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true)
    (hi : T.vertices.length<1000) (skip : EntryState → Nat → Prop)
    (policy : Policy) (L : Calls)
    (init : pricesOf L=cheapest (entriesFor T W.robot W.holes B skip)) :
    let res := (treePlan va vs ns).run policy L B
    (bestCost res.2<infCost ∧ bestCost res.2≤res.1 ∨ res.1=infCost) →
    Optimal T W (resultOf (T.dep W.robot) res.2) := by
  intro res stop
  have safe : SafeTable T.vertices.length (rows T W.robot W.holes) (pricesOf L) := by
    rw [init]; exact safe_start vs ns va ha
  have f := run_forward hi policy (treePlan va vs ns) (safe_rows vs _) L B safe
  rw [init] at f
  have eq (j : Nat) (hj : j<infCost) (le : j≤res.1) :
      bestCost res.2≤j ↔ SolvesWithin T W (j+T.dep W.robot) :=
    (best_iff res.2 hj).trans (forward_solves vs ns va ha f le)
  intro q
  constructor
  · intro sol
    obtain ⟨j,hj,le,ok⟩ := fallback_complete vs ns va ha hi skip sol
    have low : bestCost res.2≤j := by
      by_cases h : j≤res.1
      · exact (eq j hj h).mpr ok
      omega
    exact ⟨_,if_pos (by omega),by omega⟩
  · rintro ⟨z,hz,le⟩
    unfold resultOf at hz
    split at hz
    · rename_i small
      cases hz
      have sol := (eq _ small (by omega)).mp (Nat.le_refl _)
      obtain ⟨u,x,y,h,g,b⟩ := (solves_iff_scan vs ns va ha _).mp sol
      exact (solves_iff_scan vs ns va ha _).mpr ⟨u,x,y,h,g,by omega⟩
    · contradiction
#print axioms final_round
end Scan
end P2775Temporal
