import Layers
namespace Round2
open Audit

abbrev Call := Nat × Nat
abbrev RowOpt := Nat → Option Nat
def changeAt (prev curr : RowOpt) (i : Nat) : Option Call :=
  match curr i with
  | none => none
  | some j => if prev i = some j then none else some (i,j)

def changed (prev curr : RowOpt) (n : Nat) :=
  (List.range n).filterMap (changeAt prev curr)

theorem changed_iff {prev curr : RowOpt} {n i j : Nat} :
    (i,j) ∈ changed prev curr n ↔ i < n ∧ curr i = some j ∧ prev i ≠ some j := by
  unfold changed
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a,m,h⟩
    unfold changeAt at h
    cases eq : curr a with
    | none => simp [eq] at h
    | some b =>
      rw [eq] at h
      by_cases same : prev a = some b
      · simp [same] at h
      · simp [same] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨List.mem_range.mp m,eq,same⟩
  · rintro ⟨hi,h,ne⟩
    exact ⟨i,List.mem_range.mpr hi,by simp [changeAt,h,ne]⟩

structure Output where
  prev : RowOpt
  calls : List Call
  left : Nat
  right : Nat

-- AF.cpp 86-113, including callback order and prev.swap(win).
def rounds (p : Priority) (t : Tables) (n m : Nat) : Nat → Output
  | 0 => ⟨fun _ => none,[],0,0⟩
  | k+1 =>
    let a := rounds p t n m k
    let b := budget p t n m k
    ⟨b.atRow,a.calls ++ changed a.prev b.atRow n,a.left+b.left,a.right+b.right⟩

def Winner (A : Matrix) (p : Priority) (t : Tables) (m i d j : Nat) : Prop :=
  j < m ∧ A i j ≤ t.lo i + d ∧ ∀ u, u < m → A i u ≤ t.lo i + d → wins p t j u

def edgeCharge (n m : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => edgeCharge n m k + ((k+1)*n+m)

structure RoundSpec (A : Matrix) (p : Priority) (t : Tables) (n m k : Nat) (o : Output) : Prop where
  last : ∀ i j, i < n → o.prev i = some j → (i,j) ∈ o.calls
  sound : ∀ i j, (i,j) ∈ o.calls → i < n ∧ ∃ d, d < k ∧ Winner A p t m i d j
  cover : ∀ i d, i < n → d < k → ∃ j, (i,j) ∈ o.calls ∧ Winner A p t m i d j
  count : o.calls.length ≤ k*n
  left : o.left ≤ edgeCharge n m k
  right : o.right ≤ edgeCharge n m k

theorem rounds_ok {A : Matrix} {t : Tables} {n m : Nat} (s : TableSpec A n m t)
    (p : Priority) (k : Nat) : RoundSpec A p t n m k (rounds p t n m k) := by
  induction k with
  | zero =>
    constructor <;> simp [rounds,edgeCharge]
  | succ k ih =>
    let a := rounds p t n m k
    let b := budget p t n m k
    have cur : ∀ i j, i < n → b.atRow i = some j →
        (i,j) ∈ a.calls ++ changed a.prev b.atRow n := by
      intro i j hi eq
      by_cases z : a.prev i = some j
      · exact List.mem_append.mpr (Or.inl (ih.last i j hi z))
      · exact List.mem_append.mpr (Or.inr (changed_iff.mpr ⟨hi,eq,z⟩))
    obtain ⟨bl,br,wb⟩ := budget_ok s p k
    rw [rounds]
    refine ⟨cur,?_,?_,?_,?_,?_⟩
    · intro i j m
      rcases List.mem_append.mp m with old|new
      · obtain ⟨hi,d,hk,w⟩ := ih.sound i j old
        exact ⟨hi,d,by omega,w⟩
      · obtain ⟨hi,eq,_⟩ := changed_iff.mp new
        obtain ⟨x,hx,w⟩ := wb i hi
        have same := Option.some.inj (eq.symm.trans hx)
        subst x
        exact ⟨hi,k,by omega,w⟩
    · intro i d hi dk
      by_cases lt : d < k
      · obtain ⟨x,hx,w⟩ := ih.cover i d hi lt
        exact ⟨x,List.mem_append.mpr (Or.inl hx),w⟩
      · have : d=k := by omega
        subst d
        obtain ⟨x,hx,w⟩ := wb i hi
        exact ⟨x,cur _ _ hi hx,w⟩
    · have bound : (changed a.prev b.atRow n).length ≤ n :=
        Nat.le_trans (List.length_filterMap_le _ _) (by simp)
      change (a.calls ++ changed a.prev b.atRow n).length ≤ (k+1)*n
      rw [List.length_append,Nat.succ_mul]
      exact Nat.add_le_add ih.count bound
    · exact Nat.add_le_add ih.left bl
    · exact Nat.add_le_add ih.right br

structure Four where
  calls : List Call
  probes : Nat
  deriving Repr

def selectFour (A : Matrix) (p : Priority) (n m : Nat) : Four :=
  if n = 0 ∨ m = 0 then ⟨[],0⟩ else
    let t := prepare A n m
    let a := rounds p t n m 4
    ⟨a.calls,2*(t.arg.cmp+t.bottom.cmp)+n+m+a.left+a.right⟩

theorem four_empty (A : Matrix) (p : Priority) (n m : Nat) (z : n=0 ∨ m=0) :
    selectFour A p n m = ⟨[],0⟩ := by simp [selectFour,z]

structure FourSpec (A : Matrix) (p : Priority) (n m : Nat) (f : Four) : Prop where
  sound : ∀ i j, (i,j) ∈ f.calls → i < n ∧ ∃ d, d < 4 ∧ Winner A p (prepare A n m) m i d j
  cover : ∀ i d, i < n → d < 4 → ∃ j, (i,j) ∈ f.calls ∧ Winner A p (prepare A n m) m i d j
  count : f.calls.length ≤ 4*n
  probes : f.probes ≤ 37*n+25*m

theorem select_ok {A : Matrix} {n m : Nat} (a : Monge A) (p : Priority)
    (hn : 0 < n) (hm : 0 < m) : FourSpec A p n m (selectFour A p n m) := by
  have h := prepare_ok a hn hm
  have r := rounds_ok h p 4
  have eq : edgeCharge n m 4 = 10*n+4*m := by simp only [edgeCharge]; omega
  unfold selectFour
  rw [if_neg (by omega : ¬(n=0 ∨ m=0))]
  refine ⟨r.sound,r.cover,r.count,?_⟩
  exact four_probes h (Nat.le_refl (4*m)) (by rw [← eq];exact r.left)
    (by rw [← eq];exact r.right)

theorem winner_unique {A : Matrix} {p : Priority} {t : Tables} {m i d j k : Nat}
    (x : Winner A p t m i d j) (y : Winner A p t m i d k) : j = k := by
  have a := x.2.2 k y.1 y.2.1
  have b := y.2.2 j x.1 x.2.1
  unfold wins at *
  omega

-- Bind the executable four-pass cost to the previous per-segment budget.
theorem segment_charge {n R m tail low virt V calls T : Nat}
    (cap : m ≤ 9*(n+1)) (cuts : R ≤ n) (term : tail ≤ n)
    (exact : low ≤ 32*(R-1)) (windows : virt ≤ V) (c : calls ≤ 39)
    (account : T ≤ 37*(tail+low+virt)+25*(calls*m)) :
    T ≤ 37*(384*n+351+V) := by
  have := Bounds.per_segment cap cuts term exact windows c
  omega

#print axioms changed_iff
#print axioms rounds_ok
#print axioms four_empty
#print axioms select_ok
#print axioms winner_unique
#print axioms segment_charge
end Round2
