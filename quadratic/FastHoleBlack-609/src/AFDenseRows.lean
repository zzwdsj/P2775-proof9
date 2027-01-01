import AFScheduleBands
namespace P2775Temporal.AFBridge

-- These are the actual signed quantities in AF.cpp station()/chain().
-- All results concern the upper range of dense row scanning, not just
-- the number of finite source curves.
theorem station_debt_group (P a l b N x y h0 z : Int)
    (Nsmall : 1≤N ∧ N≤2) (hx : 0≤x ∧ x≤N)
    (hy : 0≤y ∧ y≤N) (hz : z=0∨z=1) (hh : 0≤h0 ∧ h0≤1)
    (band : a+l≤P ∨ b≤P)
    (K R : Int) (keq : K=a+l-x+y) (req : R=b+N-x-h0) :
    K≤P+2 ∨ R≤P+2 := by omega

theorem station_debt_output_range (P R shift J L U : Int)
    (hr : R≤P+2) (s : shift= -R) (A : 1≤L-shift)
    (cap : U≤0) (ordered : L≤U) : U-L+1≤P+3 := by omega

theorem station_surplus_group (K R J L U : Int)
    (hr : -1≤R) (lower : K+2≤L) (upper : U≤K-R+J)
    (ordered : L≤U) : U-L+1≤J := by omega

theorem ordinary_station_band (P a l b x y z m N h0 : Int)
    (hx : 0≤x ∧ x≤N) (hy : 0≤y ∧ y≤N)
    (hn : 1≤N ∧ N≤2) (hz : z=0∨z=1) (hm : 0≤m) (hh : 0≤h0 ∧ h0≤1)
    (hb : 0≤b) (hp : a+l≤P ∨ b≤P) :
    let L:=(1-z)*l+y
    let B:=b+N-x-h0-m
    let A:=a-x+z*l+max 0 (-B)
    A+L≤P+m+3 ∨ max 0 B≤P+2 := by
  rcases hz with rfl|rfl <;> simp [Int.max_def] <;> split <;> omega

theorem chain_group_band (P a l b r H d B A C : Int)
    (hr : 0≤r) (hd : 0≤d ∧ d≤r) (hh : 0≤H ∧ H≤r)
    (hb : 0≤b) (hp : a+l≤P ∨ b≤P)
    (be : B=b+r-d-H) (ae : A=a-d+max 0 (-B)) (ce : C=max 0 B) :
    A+l+r≤P+2*r ∨ C≤P+r := by
  simp [Int.max_def] at ae ce
  repeat' first | split at ae | split at ce | omega

theorem chain_release_dense (P r A l lower upper : Int)
    (h : A+l+r≤P+2*r) (hi : upper≤A+l+r) (lo : 0≤lower) :
    upper-lower+1≤P+2*r+1 := by omega

-- Width of all dense intervals when grouped by a bounded fixed coordinate
-- with at most nine cases at any coordinate. Narrow fixed coordinates
-- may scan the full interval, others scan only the widened opposite band.
structure DenseGroup where
  fixed : Nat
  tag : Nat
  width : Nat
deriving DecidableEq, Repr

def denseKey (g : DenseGroup) : SlotTriple := (g.fixed,0,g.tag)

theorem dense_key_nodup (xs : List DenseGroup)
    (h : xs.Pairwise fun a b=>denseKey a≠denseKey b) :
    (xs.map denseKey).Nodup := by
  induction xs with
  | nil=>simp
  | cons a xs ih =>
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp h
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih tail⟩
    intro m
    obtain ⟨v,vm,e⟩:=List.mem_map.mp m
    exact head v vm e.symm

theorem dense_group_count (n : Nat) (xs : List DenseGroup)
    (h : xs.Pairwise fun a b=>denseKey a≠denseKey b)
    (bounds : ∀ g∈xs,g.fixed≤n ∧ g.tag<9) :
    xs.length≤9*(n+1) := by
  have sub : ∀ x∈xs.map denseKey,x∈slotRect n 0 := by
    intro x m
    obtain ⟨g,gm,rfl⟩:=List.mem_map.mp m
    exact slot_rect_member n 0 g.fixed 0 g.tag (bounds g gm).1 (by decide) (bounds g gm).2
  have e:=nodup_subset_le (xs.map denseKey) _ (dense_key_nodup xs h) sub
  rw [List.length_map,slot_rect_length] at e
  simpa using e

theorem dense_group_bill (n P wide narrow : Nat) (xs : List DenseGroup)
    (h : xs.Pairwise fun a b=>denseKey a≠denseKey b)
    (bounds : ∀ g∈xs,g.fixed≤n ∧ g.tag<9)
    (ranges : ∀ g∈xs,g.width≤if g.fixed≤P then wide else narrow) :
    (xs.map DenseGroup.width).sum≤9*(P+1)*wide+9*(n+1)*narrow := by
  let small:=xs.filter (fun g=>decide (g.fixed≤P))
  have hp : small.Pairwise (fun a b=>denseKey a≠denseKey b) := List.Pairwise.filter _ h
  have hs : ∀ g∈small,g.fixed≤P ∧ g.tag<9 := by
    intro g m
    obtain ⟨gm,le⟩:=List.mem_filter.mp m
    exact ⟨by simpa using le,(bounds g gm).2⟩
  have sc:=dense_group_count P small hp hs
  have all:=dense_group_count n xs h bounds
  have eq (zs : List DenseGroup) :
      (zs.map (fun g=>if g.fixed≤P then wide else 0)).sum=
      (zs.filter (fun g=>decide (g.fixed≤P))).length*wide := by
    induction zs with
    | nil=>simp
    | cons g zs ih=> by_cases b:g.fixed≤P <;> simp [b,ih,Nat.add_mul] <;> omega
  have c (zs : List DenseGroup) :
      (zs.map (fun _=>narrow)).sum=zs.length*narrow := by
    induction zs with
    | nil=>simp
    | cons g zs ih=>simp [ih,Nat.add_mul]; omega
  have q:=map_sum_mono xs DenseGroup.width (fun g=>(if g.fixed≤P then wide else 0)+narrow)
    (fun g gm=>by have e:=ranges g gm; split at e <;> simp_all <;> omega)
  rw [map_sum_add,eq,c] at q
  have a:=Nat.mul_le_mul_right wide sc
  have b:=Nat.mul_le_mul_right narrow all
  change (xs.map DenseGroup.width).sum≤small.length*wide+xs.length*narrow at q
  omega

#print axioms station_debt_group
#print axioms station_debt_output_range
#print axioms station_surplus_group
#print axioms ordinary_station_band
#print axioms chain_group_band
#print axioms chain_release_dense
#print axioms dense_key_nodup
#print axioms dense_group_count
#print axioms dense_group_bill

end P2775Temporal.AFBridge