import LineCuts
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

variable {f : Nat → Nat} {xs ys us zs : List Nat} {M : PairList Nat}

def OrderedPairs (f : Nat → Nat) (M : PairList Nat) :=
  M.Pairwise fun a b => f a.1≤f b.1 ∧ f a.2≤f b.2

theorem rank_pairs (len : xs.length=ys.length) (a : xs.Pairwise fun x y => f x≤f y)
    (b : ys.Pairwise fun x y => f x≤f y) :
    ∃ M, src M=xs ∧ dst M=ys ∧ OrderedPairs f M := by
  induction xs generalizing ys with
  | nil =>
    have e : ys=[] := List.length_eq_zero_iff.mp len.symm
    exact ⟨[],rfl,e.symm,.nil⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨ax,tx⟩ := List.pairwise_cons.mp a
      obtain ⟨by',ty⟩ := List.pairwise_cons.mp b
      obtain ⟨M,rfl,rfl,o⟩ := ih (by simpa using len) tx ty
      refine ⟨(x,y)::M,rfl,rfl,List.pairwise_cons.mpr ⟨?_,o⟩⟩
      exact fun e h => ⟨ax _ (List.mem_map.mpr ⟨_,h,rfl⟩),by' _ (List.mem_map.mpr ⟨_,h,rfl⟩)⟩
#print axioms rank_pairs

theorem OrderedPairs.one_way (o : OrderedPairs f M) (i : Nat) : Directed (past f i) M := by
  induction M with
  | nil => simp [Directed]
  | cons e M ih =>
    obtain ⟨hd,tl⟩ := List.pairwise_cons.mp o
    intro a ma ha hb b mb hc he
    rcases List.mem_cons.mp ma with rfl|ta
    · rcases List.mem_cons.mp mb with rfl|mb
      · simp_all
      · have := (hd _ mb).2
        simp only [past,decide_eq_true_eq,decide_eq_false_iff_not] at hb he
        omega
    · rcases List.mem_cons.mp mb with rfl|mb
      · have := (hd _ ta).1
        simp only [past,decide_eq_true_eq,decide_eq_false_iff_not] at ha hc
        omega
      · exact ih tl a ta ha hb b mb hc he
#print axioms OrderedPairs.one_way

theorem OrderedPairs.exact (o : OrderedPairs f M) (n : Nat) :
    cost (lineDist f n) M=lineBill f (src M) (dst M) n := by
  induction n with
  | zero =>
    clear o
    induction M with
    | nil => rfl
    | cons e M ih =>
      cases e
      simp [cost,lineDist,lineBill] at ih ⊢
      exact ih
  | succ n ih =>
    rw [line_succ,line_cost_step,ih,line_cut,(o.one_way _).exact_cost]
#print axioms OrderedPairs.exact

theorem line_perm (a : xs.Perm us) (b : ys.Perm zs) (f : Nat → Nat) (n : Nat) :
    lineBill f xs ys n=lineBill f us zs n := by
  unfold lineBill
  congr 1
  apply List.map_inj_left.mpr
  intro i _
  rw [balanceAt,balanceAt,a.countP_eq,b.countP_eq]
#print axioms line_perm

theorem line_match (f : Nat → Nat) (len : xs.length=ys.length) :
    ∃ M, (src M).Perm xs ∧ (dst M).Perm ys ∧ OrderedPairs f M ∧
      ∀ n, cost (lineDist f n) M=lineBill f xs ys n := by
  have a := nearest_perm f xs
  have b := nearest_perm f ys
  obtain ⟨M,h,k,o⟩ := rank_pairs (a.length_eq.trans (len.trans b.length_eq.symm))
    (nearest_order f _) (nearest_order f _)
  exact ⟨M,h.symm ▸ a,k.symm ▸ b,o,fun n => by rw [o.exact,h,k,line_perm a b]⟩
#print axioms line_match

theorem cancel_direct (same : f x=f z) (xs ys : List Nat) (i : Nat) :
    balanceAt f (x::xs) (z::ys) i=balanceAt f xs ys i := by
  simp only [balanceAt,List.countP_cons,past,same]
  omega
#print axioms cancel_direct

theorem line_direct (same : f x=f z) (xs ys : List Nat) (n : Nat) :
    lineBill f (x::xs) (z::ys) n=lineBill f xs ys n := by
  simp only [lineBill,cancel_direct same]
#print axioms line_direct

theorem line_reserve (fixed : PairList Nat) (agree : ∀ e∈fixed, f e.1=f e.2)
    (len : xs.length=ys.length) :
    ∃ M, (src M).Perm xs ∧ (dst M).Perm ys ∧ OrderedPairs f M ∧
      ∀ n, cost (lineDist f n) M=lineBill f (src fixed++xs) (dst fixed++ys) n := by
  obtain ⟨M,a,b,o,price⟩ := line_match f len
  refine ⟨M,a,b,o,fun n => ?_⟩
  rw [price]
  induction fixed with
  | nil => rfl
  | cons e L ih =>
    change _ = lineBill _ (e.1::(src L++xs)) (e.2::(dst L++ys)) _
    rw [line_direct (agree _ (.head _))]
    exact ih fun q h => agree q (.tail _ h)
#print axioms line_reserve

end Scan
end P2775Temporal
