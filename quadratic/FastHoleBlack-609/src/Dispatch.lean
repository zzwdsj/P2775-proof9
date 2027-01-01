import Selector
namespace Bridge
open Audit Round2

-- Ascending columns, strict replacement. none denotes w = -1.
def sweep (ok : Nat → Bool) (p : Priority) : Nat → Option Nat
  | 0 => none
  | m+1 => let w := sweep ok p m
           if ok m then pick p w (some m) else w

def First (ok : Nat → Bool) (p : Priority) (m : Nat) : Option Nat → Prop
  | none => ∀ j, j < m → ok j = false
  | some j => j < m ∧ ok j = true ∧ ∀ u, u < m → ok u = true →
      p u ≤ p j ∧ (p u = p j → j ≤ u)

theorem sweep_ok (ok : Nat → Bool) (p : Priority) (m : Nat) :
    First ok p m (sweep ok p m) := by
  induction m with
  | zero => simp [sweep, First]
  | succ m ih =>
    rw [sweep]
    cases w : sweep ok p m with
    | none =>
      rw [w] at ih
      simp only [First] at ih
      cases e : ok m with
      | false =>
        simp only [Bool.false_eq_true,if_false,First]
        intro j hj
        by_cases h : j=m
        · exact h.symm ▸ e
        · exact ih j (by omega)
      | true =>
        simp only [if_true,pick,First]
        refine ⟨by omega,e,?_⟩
        intro u hu ou
        by_cases h : u=m
        · subst u; omega
        · rw [ih u (by omega)] at ou; contradiction
    | some j =>
      rw [w] at ih
      obtain ⟨jm,oj,b⟩ := ih
      cases e : ok m with
      | false =>
        simp only [Bool.false_eq_true,if_false,First]
        refine ⟨by omega,oj,?_⟩
        intro u hu ou
        have ne : u ≠ m := by intro h; subst u; rw [e] at ou; contradiction
        exact b u (by omega) ou
      | true =>
        simp only [if_true,pick]
        split
        · refine ⟨by omega,e,?_⟩
          intro u hu ou
          by_cases h : u=m
          · subst u; omega
          · have := b u (by omega) ou; omega
        · refine ⟨by omega,oj,?_⟩
          intro u hu ou
          by_cases h : u=m
          · subst u; omega
          · exact b u (by omega) ou

def smallWin (A : Matrix) (p : Priority) (m i d : Nat) : Option Nat :=
  let arg := (sweep (fun _ => true) (fun j => -A i j) m).getD 0
  sweep (fun j => decide (A i j ≤ A i arg + d)) p m

def Near (A : Matrix) (m i d j : Nat) : Prop :=
  ∀ u, u < m → A i j ≤ A i u + d

def Top (A : Matrix) (p : Priority) (n m i d j : Nat) : Prop :=
  j < m ∧ Near A m i d j ∧ ∀ u, u < m → Near A m i d u →
    p u ≤ p j ∧ (p u = p j → if m ≤ 3 ∨ n ≤ 2 then j ≤ u else
      let h := (prepare A n m).h
      h j ≤ h u ∧ (h j = h u → u ≤ j))

variable {A : Matrix} {p : Priority} {n m i d j : Nat}

theorem smallWin_ok (sm : m ≤ 3 ∨ n ≤ 2) (hm : 0 < m) (A : Matrix)
    (p : Priority) (i d : Nat) :
    ∃ j, smallWin A p m i d = some j ∧ Top A p n m i d j := by
  have b := sweep_ok (fun _ => true) (fun j => -A i j) m
  unfold smallWin
  cases h : sweep (fun _ => true) (fun j => -A i j) m with
  | none =>
    rw [h] at b
    have := b 0 hm
    contradiction
  | some x =>
    rw [h] at b
    obtain ⟨xm,_,best⟩ := b
    let ok := fun j => decide (A i j ≤ A i x + d)
    have eq : ∀ u, ok u = true ↔ Near A m i d u := by
      intro u
      simp only [ok,decide_eq_true_eq,Near]
      constructor
      · intro h k hk
        have : -A i k ≤ -A i x := (best k hk rfl).1
        omega
      · intro z; exact z x xm
    have c := sweep_ok ok p m
    change ∃ j, sweep ok p m = some j ∧ _
    cases e : sweep ok p m with
    | none =>
      rw [e] at c
      have f := c x xm
      simp [ok] at f
      omega
    | some j =>
      rw [e] at c
      obtain ⟨jm,oj,hj⟩ := c
      refine ⟨j,rfl,jm,(eq j).mp oj,?_⟩
      intro u um hu
      rw [if_pos sm]
      exact hj u um ((eq u).mpr hu)

-- One row's d loop. prev advances even when no call was issued.
def rowLoop (w : Nat → Option Nat) (i : Nat) : Nat → Option Nat × List Call
  | 0 => (none,[])
  | k+1 =>
    let a := rowLoop w i k
    (w k,a.2 ++ (if w k = a.1 then [] else (w k).toList.map (fun j => (i,j))))

theorem row_ok {w : Nat → Option Nat} {P : Nat → Nat → Prop}
    (h : ∀ d, ∃ j, w d = some j ∧ P d j) (i k : Nat) :
    let o := rowLoop w i k
    (∀ j, o.1 = some j → (i,j) ∈ o.2) ∧
    (∀ a j, (a,j) ∈ o.2 → a = i ∧ ∃ d, d < k ∧ P d j) ∧
    (∀ d, d < k → ∃ j, (i,j) ∈ o.2 ∧ P d j) ∧ o.2.length ≤ k := by
  induction k with
  | zero => simp [rowLoop]
  | succ k ih =>
    obtain ⟨w1,eq,good⟩ := h k
    obtain ⟨last,prev,cover,cnt⟩ := ih
    let xs := (rowLoop w i k).2
    let ys := if some w1 = (rowLoop w i k).1 then [] else [(i,w1)]
    have mem : (i,w1) ∈ xs ++ ys := by
      unfold ys
      split
      next e => exact List.mem_append.mpr (Or.inl (last _ e.symm))
      next => simp
    simp only [rowLoop,eq,Option.toList,List.map_cons,List.map_nil]
    refine ⟨?_,?_,?_,?_⟩
    · intro j e; cases e; exact mem
    · intro a j m
      rcases List.mem_append.mp m with old|new
      · obtain ⟨rfl,d,lt,b⟩ := prev _ _ old
        exact ⟨rfl,d,by omega,b⟩
      · split at new
        · contradiction
        · simp at new
          obtain ⟨rfl,rfl⟩ := new
          exact ⟨rfl,k,by omega,good⟩
    · intro d hd
      by_cases h : d=k
      · subst d; exact ⟨w1,mem,good⟩
      · obtain ⟨j,m,b⟩ := cover d (by omega)
        exact ⟨j,List.mem_append.mpr (Or.inl m),b⟩
    · rw [List.length_append]
      split <;> simp only [List.length_nil,List.length_cons] <;> omega

def rows (A : Matrix) (p : Priority) (m i : Nat) :=
  (rowLoop (smallWin A p m i) i 4).2

def dispatch (A : Matrix) (p : Priority) (n m : Nat) : Four :=
  if n=0 ∨ m=0 then ⟨[],0⟩ else
  if m ≤ 3 ∨ n ≤ 2 then ⟨(List.range n).flatMap (rows A p m),5*n*m⟩
  else selectFour A p n m

theorem big_top (s : TableSpec A n m (prepare A n m)) (hi : i < n)
    (big : ¬(m ≤ 3 ∨ n ≤ 2)) (w : Winner A p (prepare A n m) m i d j) :
    Top A p n m i d j := by
  obtain ⟨⟨x,xm,e⟩,lb⟩ := s.row i hi
  rw [s.diff] at e
  have eq : ∀ u, Near A m i d u ↔ A i u ≤ (prepare A n m).lo i + d := by
    intro u
    constructor
    · intro h; have := h x xm; omega
    · intro h v vm
      have := lb v vm
      rw [s.diff] at this
      omega
  refine ⟨w.1,(eq j).mpr w.2.1,?_⟩
  intro u um ne
  rw [if_neg big]
  exact w.2.2 u um ((eq u).mp ne)

#print axioms sweep_ok
#print axioms smallWin_ok
#print axioms row_ok
#print axioms big_top
end Bridge
