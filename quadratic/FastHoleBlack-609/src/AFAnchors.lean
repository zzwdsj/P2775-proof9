import AFProjectSlope
namespace AFProject
theorem sorted_sublist_get_shift {xs ys:List Int} (h:xs.Sublist ys)
    (hs:ys.Pairwise (·≤·)) (i:Nat) (hi:i<xs.length) :
    xs[i] ≤ ys[i+(ys.length-xs.length)]'(by have hl:=h.length_le; omega) := by
  induction h generalizing i with
  | slnil => simp at hi
  | @cons x y a h ih =>
    have hp:=List.pairwise_cons.mp hs
    have hl:=h.length_le
    have hh:i+((a::y).length-x.length)= (i+(y.length-x.length))+1 := by simp; omega
    simp only [hh,List.getElem_cons_succ]
    exact ih hp.2 i hi
  | @cons₂ x y a h ih =>
    have hp:=List.pairwise_cons.mp hs
    have hl:=h.length_le
    cases i with
    | zero =>
      have hh:((a::y).length-(a::x).length)=y.length-x.length := by simp
      simp only [Nat.zero_add,List.getElem_cons_zero,hh]
      by_cases hd:y.length-x.length=0
      · simp [hd]
      · have hk:0<y.length-x.length := by omega
        exact List.pairwise_iff_getElem.mp hs 0 (y.length-x.length) (by simp) (by simp;omega) hk
    | succ i =>
      have hh:(i+1)+((a::y).length-(a::x).length) = (i+(y.length-x.length))+1 := by simp; omega
      simp only [hh,List.getElem_cons_succ]
      exact ih hp.2 i (by simp at hi; omega)

theorem sorted_sublist_rank_shift (R:Int) {xs ys:List Int} (hsub:xs.Sublist ys)
    (hR:0≤R) (hY:∀ v∈ys,-R≤v∧v≤R) (hs:ys.Pairwise (·≤·)) (p:Int) :
    rank R xs (p-((ys.length-xs.length):Nat)) ≤ rank R ys p := by
  have hlen:=hsub.length_le
  let h:Int:= (ys.length-xs.length:Nat)
  have hh: h=(ys.length:Int)-xs.length := by dsimp [h]; omega
  change rank R xs (p-h) ≤ rank R ys p
  by_cases hn:p-h<0
  · rw [show rank R xs (p-h)=-R by simp [rank,hn]]
    exact (rank_bounds R ys hR hY p).1
  · by_cases hi:(ys.length:Int)≤p
    · rw [show rank R ys p=R by simp [rank,hi,show ¬p<0 by omega]]
      exact (rank_bounds R xs hR (fun z hz=>hY z (hsub.subset hz)) (p-h)).2
    · have hx:(p-h).toNat<xs.length := by omega
      have hy:p.toNat<ys.length := by omega
      simp only [rank,hn,if_false,show ¬(xs.length:Int)≤p-h by omega,
        show ¬p<0 by omega,hi,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy,Option.getD_some]
      have hidx:(p-h).toNat+(ys.length-xs.length)=p.toNat := by omega
      have ho:=sorted_sublist_get_shift hsub hs ((p-h).toNat) hx
      simp only [hidx] at ho
      exact ho

theorem sortedMerge_perm (G W:List Int) : (sortedMerge G W).Perm (G++W) :=
  List.merge_perm_append _

theorem sortedMerge_assoc (G D C:List Int) (hG:G.Pairwise (·≤·)) (hD:D.Pairwise (·≤·)) (hC:C.Pairwise (·≤·)) :
    sortedMerge G (sortedMerge D C) = sortedMerge (sortedMerge G D) C := by
  apply List.Perm.eq_of_sorted (fun a b _ _ hab hba=>Int.le_antisymm hab hba)
  · exact sortedMerge_order G _ hG (sortedMerge_order D C hD hC)
  · exact sortedMerge_order _ C (sortedMerge_order G D hG hD) hC
  · have p1 := (sortedMerge_perm G (sortedMerge D C)).trans ((List.Perm.refl G).append (sortedMerge_perm D C))
    have p2 := (sortedMerge_perm (sortedMerge G D) C).trans ((sortedMerge_perm G D).append (List.Perm.refl C))
    rw [List.append_assoc] at p2
    exact p1.trans p2.symm

theorem merge_drop_centers (R:Int) (G D C:List Int) (hR:0≤R)
    (hG:∀ v∈G,-R≤v∧v≤R) (hD:∀ v∈D,-R≤v∧v≤R) (hC:∀ v∈C,-R≤v∧v≤R)
    (hsG:G.Pairwise (·≤·)) (hsD:D.Pairwise (·≤·)) (hsC:C.Pairwise (·≤·)) (p:Int) :
    rank R (sortedMerge G D) (p-C.length) ≤ rank R (sortedMerge G (sortedMerge D C)) p := by
  rw [sortedMerge_assoc G D C hsG hsD hsC]
  let A:=sortedMerge G D
  change rank R A (p-C.length) ≤ rank R (sortedMerge A C) p
  have hsub:=old_sublist_merge A C
  have h:=sorted_sublist_rank_shift R hsub hR
    (sortedMerge_bound R A C (sortedMerge_bound R G D hG hD) hC)
    (sortedMerge_order A C (sortedMerge_order G D hsG hsD) hsC) p
  simp only [sortedMerge_length,Nat.add_sub_cancel_left] at h
  exact h

def anchor (R:Int) (G:List Int) (H t:Int) := price R G (t-H-32)
def virtualRow (R:Int) (G W:List Int) (H t:Int) (v:Nat) :=
  (project R G W (t-H-32) v).1
def slope (f:Int→Int) (t:Int) := f (t+1)-f t
theorem anchor_slope (R:Int) (G:List Int) (H t:Int) :
    slope (anchor R G H) t = rank R G (t-H-32) := by
  simp only [slope,anchor]
  rw [show t+1-H-32=t-H-32+1 by omega,price_slope]
theorem virtual_slope (R:Int) (G W:List Int) (hR:0≤R)
    (hG:∀ v∈G,-R≤v∧v≤R) (hW:∀ v∈W,-R≤v∧v≤R)
    (hsG:G.Pairwise (·≤·)) (hsW:W.Pairwise (·≤·)) (H t:Int) (v:Nat) (hv:v≤W.length) :
    slope (fun t=>virtualRow R G W H t v) t = rank R (sortedMerge G (W.take v)) (t-H-32) := by
  simp only [slope,virtualRow]
  rw [show t+1-H-32=t-H-32+1 by omega,
    project_as_merge R G W hR hG hW hsG hsW _ v hv,
    project_as_merge R G W hR hG hW hsG hsW _ v hv]
  have h := price_slope R (sortedMerge G (W.take v)) (t-H-32)
  omega

theorem virtual_upper_anchor (R:Int) (G W:List Int) (hR:0≤R)
    (hG:∀ v∈G,-R≤v∧v≤R) (hW:∀ v∈W,-R≤v∧v≤R)
    (hsG:G.Pairwise (·≤·)) (hsW:W.Pairwise (·≤·)) (H t:Int) (v:Nat) (hv:v≤W.length) :
    slope (fun t=>virtualRow R G W H t v) t ≤ slope (anchor R G H) t := by
  rw [virtual_slope R G W hR hG hW hsG hsW H t v hv, anchor_slope]
  exact sorted_sublist_rank R (old_sublist_merge G (W.take v)) hR
    (sortedMerge_bound R G (W.take v) hG (fun z hz=>hW z ((List.take_sublist v W).subset hz)))
    (sortedMerge_order G (W.take v) hsG hsW.take) _

theorem virtual_lower_anchor (R:Int) (G D C:List Int) (hR:0≤R)
    (hG:∀ v∈G,-R≤v∧v≤R) (hD:∀ v∈D,-R≤v∧v≤R) (hC:∀ v∈C,-R≤v∧v≤R)
    (hsG:G.Pairwise (·≤·)) (hsD:D.Pairwise (·≤·)) (hsC:C.Pairwise (·≤·))
    (H t:Int) (v:Nat) (hv:v≤(sortedMerge D C).length) :
    slope (anchor R (sortedMerge G D) (H+C.length)) t ≤
        slope (fun t=>virtualRow R G (sortedMerge D C) H t v) t := by
  let W := sortedMerge D C
  rw [anchor_slope, virtual_slope R G W hR hG (sortedMerge_bound R D C hD hC)
    hsG (sortedMerge_order D C hsD hsC) H t v hv]
  rw [show t-(H+C.length)-32=(t-H-32)-C.length by omega]
  have h1:=merge_drop_centers R G D C hR hG hD hC hsG hsD hsC (t-H-32)
  have h2:=sorted_sublist_rank R (merge_prefix_sublist G W v W.length hv) hR
    (sortedMerge_bound R G (W.take W.length) hG
      (fun z hz=>sortedMerge_bound R D C hD hC z ((List.take_sublist W.length W).subset hz)))
    (sortedMerge_order G (W.take W.length) hsG (sortedMerge_order D C hsD hsC).take) (t-H-32)
  rw [List.take_length] at h2
  exact Int.le_trans h1 h2

-- Between two consecutive stations in one residue class modulo LOOK=6.
-- G,D,C and D',C' are sorted absolute-price lists in common origin coordinates.
theorem six_anchor_adjacent (R:Int) (G D C D' C':List Int) (hR:0≤R)
    (hG:∀ v∈G,-R≤v∧v≤R) (hD:∀ v∈D,-R≤v∧v≤R) (hC:∀ v∈C,-R≤v∧v≤R)
    (hD':∀ v∈D',-R≤v∧v≤R) (hC':∀ v∈C',-R≤v∧v≤R)
    (hsG:G.Pairwise (·≤·)) (hsD:D.Pairwise (·≤·)) (hsC:C.Pairwise (·≤·))
    (hsD':D'.Pairwise (·≤·)) (hsC':C'.Pairwise (·≤·))
    (H t:Int) (v u:Nat) (hv:v≤(sortedMerge D C).length) (hu:u≤(sortedMerge D' C').length) :
    slope (fun t=>virtualRow R (sortedMerge G D) (sortedMerge D' C') (H+C.length) t u) t ≤
      slope (fun t=>virtualRow R G (sortedMerge D C) H t v) t :=
  Int.le_trans
    (virtual_upper_anchor R _ _ hR (sortedMerge_bound R G D hG hD)
      (sortedMerge_bound R D' C' hD' hC') (sortedMerge_order G D hsG hsD)
      (sortedMerge_order D' C' hsD' hsC') (H+C.length) t u hu)
    (virtual_lower_anchor R G D C hR hG hD hC hsG hsD hsC H t v hv)

theorem virtual_same_station (R:Int) (G W:List Int) (hR:0≤R)
    (hG:∀ v∈G,-R≤v∧v≤R) (hW:∀ v∈W,-R≤v∧v≤R)
    (hsG:G.Pairwise (·≤·)) (hsW:W.Pairwise (·≤·)) (H t:Int) (v u:Nat)
    (hv:v≤u) (hu:u≤W.length) :
    slope (fun t=>virtualRow R G W H t u) t ≤ slope (fun t=>virtualRow R G W H t v) t := by
  simp only [slope,virtualRow]
  rw [show t+1-H-32=t-H-32+1 by omega]
  exact project_slope_mono R G W hR hG hW hsG hsW (t-H-32) v u hv hu

theorem row_slope_order (f:Nat→Int→Int) (N:Nat)
    (h:∀ i, i+1<N → ∀ t,slope (f (i+1)) t ≤ slope (f i) t)
    (i j:Nat) (hij:i≤j) (hj:j<N) (t:Int) :
    slope (f j) t ≤ slope (f i) t := by
  induction j with
  | zero =>
    have hi:i=0:=by omega
    simp [hi]
  | succ j ih =>
    by_cases he:i=j+1
    · simp [he]
    · exact Int.le_trans (h j hj t) (ih (by omega) (by omega))

theorem interval_slope_order (f g:Int→Int) (h:∀ t,slope g t≤slope f t) (t:Int) (l:Nat) :
    g (t+l)-g t ≤ f (t+l)-f t := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hs:=h (t+l)
    simp only [slope] at hs
    simp only [Int.natCast_succ,←Int.add_assoc]
    omega

-- Exact matrix in batchRows: entry c_j cancels; duplicate debts and skipped rows allowed.
theorem batchRows_monge (f:Nat→Int→Int) (N:Nat)
    (h:∀ i,i+1<N→∀ t,slope (f (i+1)) t≤slope (f i) t)
    (b c:Nat→Int) (hb:∀ p q,p≤q→b p≤b q)
    (i j p q:Nat) (hi:i≤j) (hj:j<N) (hp:p≤q) :
    (c p+f i (b p))+(c q+f j (b q)) ≤ (c q+f i (b q))+(c p+f j (b p)) := by
  have ht:=hb p q hp
  let l := (b q-b p).toNat
  have hl:b p+l=b q := by dsimp [l]; omega
  have hh:=interval_slope_order (f i) (f j) (fun t=>row_slope_order f N h i j hi hj t) (b p) l
  rw [hl] at hh
  omega
end AFProject

#print axioms AFProject.sorted_sublist_get_shift
#print axioms AFProject.sorted_sublist_rank_shift
#print axioms AFProject.sortedMerge_perm
#print axioms AFProject.sortedMerge_assoc
#print axioms AFProject.merge_drop_centers
#print axioms AFProject.anchor_slope
#print axioms AFProject.virtual_slope
#print axioms AFProject.virtual_upper_anchor
#print axioms AFProject.virtual_lower_anchor
#print axioms AFProject.six_anchor_adjacent
#print axioms AFProject.virtual_same_station
#print axioms AFProject.row_slope_order
#print axioms AFProject.interval_slope_order
#print axioms AFProject.batchRows_monge

