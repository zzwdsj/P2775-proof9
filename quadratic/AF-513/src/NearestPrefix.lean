import NetBudget
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x : Nat} {A B : Holes} {p : PairList Nat}

def weight (w : Nat → Nat) (l : List Nat) := (l.map w).sum
def credit (w : Nat → Nat) (t x : Nat) := t - w x
def nearest (w : Nat → Nat) (l : List Nat) :=
  l.mergeSort (fun i j => decide (w i ≤ w j))

variable {f : Nat → Nat} {l r : List Nat} {k t : Nat}

theorem weight_append (f : Nat → Nat) (l r : List Nat) :
    weight f (l++r) = weight f l + weight f r := by
  simp only [weight,List.map_append,sum_join]

theorem nearest_perm (f : Nat → Nat) (l : List Nat) : (nearest f l).Perm l :=
  List.mergeSort_perm _ _

theorem nearest_order (f : Nat → Nat) (l : List Nat) :
    (nearest f l).Pairwise (fun i j => f i ≤ f j) := by
  unfold nearest
  have h := List.sorted_mergeSort (le:=fun i j => decide (f i ≤ f j))
    (by intro i j k; simp; omega) (by intro i j; simp; omega) l
  simpa using h

theorem price_floor (f : Nat → Nat) (t : Nat) (l : List Nat) :
    l.length*t ≤ weight f l + weight (credit f t) l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.length_cons,Nat.succ_mul,weight,List.map_cons,List.sum_cons,credit] at ih ⊢
    omega

theorem credit_cap (f : Nat → Nat) (t : Nat) (l : List Nat) :
    weight (credit f t) l ≤ l.length*t := by
  induction l with
  | nil => simp [weight]
  | cons x l ih =>
    simp only [List.length_cons,Nat.succ_mul,weight,List.map_cons,List.sum_cons,credit] at ih ⊢
    omega

theorem pick_floor (f : Nat → Nat) (t : Nat) (nd : l.Nodup) (nr : r.Nodup) (sub : r ⊆ l) :
    r.length*t ≤ weight f r + weight (credit f t) l := by
  have eq : weight (credit f t) l = _ := weight_perm (split_subset nr nd sub) (credit f t)
  change _ = weight _ _ at eq
  rw [eq,weight_append]
  exact Nat.le_trans (price_floor f t r) (by omega)

-- A sorted prefix attains the threshold bound. The lower limit also covers k=0.
theorem prefix_tight (ordered : l.Pairwise (fun i j => f i ≤ f j))
    (bound : k ≤ l.length) (lower : ∀ z∈l, t ≤ f z) :
    ∃ b, t ≤ b ∧ weight f (l.take k) + weight (credit f b) l = k*b := by
  induction k generalizing l t with
  | zero =>
    refine ⟨t,Nat.le_refl _,?_⟩
    have zero : weight (credit f t) l=0 := by
      clear ordered bound
      induction l with
      | nil => rfl
      | cons x l ih =>
        have h := ih (fun z hz => lower z (.tail _ hz))
        have no : credit f t x=0 := Nat.sub_eq_zero_of_le (lower x (.head _))
        simpa [weight,no] using h
    rw [zero]
    simp [weight]
  | succ k ih =>
    cases l with
    | nil => simp at bound
    | cons x l =>
      obtain ⟨le,tail⟩ := List.pairwise_cons.mp ordered
      obtain ⟨b,h,eq⟩ := ih tail (by simpa using bound) le
      refine ⟨b,Nat.le_trans (lower x (.head _)) h,?_⟩
      simp only [List.take_succ_cons,weight,List.map_cons,List.sum_cons,Nat.succ_mul,credit] at eq ⊢
      omega

theorem prefix_minimal (ordered : l.Pairwise (fun i j => f i ≤ f j))
    (nd : l.Nodup) (nr : r.Nodup) (sub : r ⊆ l) :
    weight f (l.take r.length) ≤ weight f r := by
  have size := (split_subset nr nd sub).length_eq
  rw [List.length_append] at size
  obtain ⟨t,_,eq⟩ := prefix_tight ordered (k:=r.length) (by omega) (t:=0) (fun _ _ => Nat.zero_le _)
  have := pick_floor f t nd nr sub
  omega

#print axioms prefix_tight
#print axioms prefix_minimal

end P2775Temporal
