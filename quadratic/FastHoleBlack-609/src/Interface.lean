import Dispatch
namespace Bridge
open Audit Round2

def atQ (q : Nat) (xs : List Call) := xs.filter (fun x => x.1 == q)

theorem atQ_append (i : Nat) (a b : List Call) :
    atQ i (a ++ b) = atQ i a ++ atQ i b := by simp [atQ,List.filter_append]

theorem change_length (u v : RowOpt) (n i : Nat) :
    (atQ i (changed u v n)).length ≤ 1 := by
  induction n with
  | zero => simp [changed,atQ]
  | succ n ih =>
    have eq : changed u v (n+1) = changed u v n ++ (changeAt u v n).toList := by
      simp [changed,List.range_succ,List.filterMap_append,List.filterMap_cons]
      cases changeAt u v n <;> rfl
    rw [eq,atQ_append,List.length_append]
    by_cases h : i=n
    · subst i
      have z : atQ n (changed u v n) = [] := by
        apply List.filter_eq_nil_iff.mpr
        rintro ⟨q,j⟩ mem
        have := (changed_iff.mp mem).1
        simp [show q ≠ n by omega]
      rw [z]
      cases changeAt u v n with
      | none => simp [atQ]
      | some x =>
        rw [List.length_nil,Nat.zero_add]
        exact List.length_filter_le (fun a : Call => a.1 == n) [x]
    · have z : atQ i (changeAt u v n).toList = [] := by
        unfold changeAt
        cases v n with
        | none => rfl
        | some j => split <;> simp [atQ,Ne.symm h]
      rw [z]; exact ih

theorem round_length (p : Priority) (t : Tables) (n m k i : Nat) :
    (atQ i (rounds p t n m k).calls).length ≤ k := by
  induction k with
  | zero => simp [rounds,atQ]
  | succ k ih =>
    simp only [rounds,atQ_append,List.length_append]
    exact Nat.add_le_add ih (change_length _ _ _ _)

theorem flat_bound {α β : Type} (f : α → List β) (xs : List α) (k : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ k) :
    (xs.flatMap f).length ≤ k*xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := ih (fun x m => h x (List.mem_cons_of_mem _ m))
    have := h a (by simp)
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

theorem by_row (f : Nat → List Call) (h : ∀ r a b, (a,b) ∈ f r → a=r)
    (q n : Nat) :
    atQ q ((List.range n).flatMap f) = if q < n then f q else [] := by
  induction n with
  | zero => simp [atQ]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,atQ_append,ih]
    by_cases e : q=n
    · subst q
      have all : atQ n (f n) = f n := by
        apply List.filter_eq_self.mpr
        rintro ⟨a,b⟩ m
        exact beq_iff_eq.mpr (h n a b m)
      simp [all]
    · have z : atQ q (f n) = [] := by
        apply List.filter_eq_nil_iff.mpr
        rintro ⟨a,b⟩ m
        have := h n a b m
        simp [show a ≠ q by omega]
      simp [z,show q < n+1 ↔ q < n by omega]

structure Contract (A : Matrix) (p : Priority) (n m : Nat) (o : Four) : Prop where
  sound : ∀ i j, (i,j) ∈ o.calls → i < n ∧ ∃ d, d < 4 ∧ Top A p n m i d j
  cover : ∀ i d, i < n → d < 4 → 0 < m → ∃ j, (i,j) ∈ o.calls ∧ Top A p n m i d j
  perRow : ∀ i, (atQ i o.calls).length ≤ 4
  count : o.calls.length ≤ 4*n
  probes : o.probes ≤ 37*n+25*m

-- Small branch does not use Monge. This is the four=true entry point.
theorem dispatch_ok {A : Matrix} {n m : Nat} (p : Priority)
    (mon : 3 < m → 2 < n → Monge A) :
    Contract A p n m (dispatch A p n m) := by
  unfold dispatch
  split
  next zero =>
    constructor
    · simp
    · intro i d hi hd hm; omega
    · simp [atQ]
    · simp
    · simp
  next nz =>
    have hm : 0 < m := by omega
    have hn : 0 < n := by omega
    split
    next sm =>
      have r := fun i => row_ok (P := Top A p n m i)
        (smallWin_ok sm hm A p i) i 4
      have count : ∀ i, (rows A p m i).length ≤ 4 := fun i => (r i).2.2.2
      constructor
      · intro i j mem
        obtain ⟨q,hq,mq⟩ := List.mem_flatMap.mp mem
        obtain ⟨rfl,b⟩ := (r q).2.1 i j mq
        exact ⟨List.mem_range.mp hq,b⟩
      · intro i d hi hd _
        obtain ⟨j,b,w⟩ := (r i).2.2.1 d hd
        exact ⟨j,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,b⟩,w⟩
      · intro i
        dsimp only
        rw [by_row (rows A p m) (fun q a b h => ((r q).2.1 a b h).1)]
        split
        · exact count _
        · simp
      · simpa using flat_bound (rows A p m) (List.range n) 4 (fun i _ => count i)
      · change 5*n*m ≤ 37*n+25*m
        rcases sm with sm|sm
        · have := Nat.mul_le_mul_left (5*n) sm; omega
        · have := Nat.mul_le_mul_right m (show 5*n ≤ 10 by omega); omega
    next big =>
      have a := mon (by omega) (by omega)
      have t := prepare_ok a hn hm
      have b := select_ok a p hn hm
      refine ⟨?_,?_,?_,b.count,b.probes⟩
      · intro i j mem
        obtain ⟨hi,d,hd,w⟩ := b.sound i j mem
        exact ⟨hi,d,hd,big_top t hi big w⟩
      · intro i d hi hd _
        obtain ⟨j,mem,w⟩ := b.cover i d hi hd
        exact ⟨j,mem,big_top t hi big w⟩
      · intro i
        rw [selectFour,if_neg nz]
        exact round_length _ _ _ _ _ _

#print axioms atQ_append
#print axioms change_length
#print axioms round_length
#print axioms flat_bound
#print axioms by_row
#print axioms dispatch_ok
end Bridge
