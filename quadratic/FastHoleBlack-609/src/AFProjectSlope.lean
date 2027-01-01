import AFProjectKernel
namespace AFProject
theorem old_sublist_merge (G W : List Int) : G.Sublist (sortedMerge G W) := by
  match G,W with
  | [],W => simp [sortedMerge,List.merge.eq_1]
  | g::G,[] => rw [sortedMerge_nil]; exact List.Sublist.refl _
  | g::G,w::W =>
    by_cases h:g≤w
    · simp only [sortedMerge,List.merge.eq_3,decide_eq_true_eq,h,if_true]
      exact List.Sublist.cons₂ g (old_sublist_merge G (w::W))
    · simp only [sortedMerge,List.merge.eq_3,decide_eq_true_eq,h,if_false]
      exact List.Sublist.cons w (old_sublist_merge (g::G) W)
termination_by G.length+W.length
decreasing_by all_goals simp_wf <;> omega
theorem merge_prefix_sublist (G W : List Int) (v u:Nat) (hv:v≤u) :
    (sortedMerge G (W.take v)).Sublist (sortedMerge G (W.take u)) := by
  match G,W,v,u with
  | [],W,v,u =>
    simp only [sortedMerge,List.merge.eq_1]
    have h := List.take_sublist v (W.take u)
    rwa [List.take_take,Nat.min_eq_left hv] at h
  | g::G,[],v,u => simp [sortedMerge_nil]
  | g::G,w::W,0,u =>
    simp only [List.take_zero,sortedMerge_nil]
    exact old_sublist_merge (g::G) ((w::W).take u)
  | g::G,w::W,v+1,0 => omega
  | g::G,w::W,v+1,u+1 =>
    simp only [List.take_succ_cons,sortedMerge,List.merge.eq_3,decide_eq_true_eq]
    by_cases h:g≤w
    · simp only [h,if_true]
      exact List.Sublist.cons₂ g (merge_prefix_sublist G (w::W) (v+1) (u+1) hv)
    · simp only [h,if_false]
      exact List.Sublist.cons₂ w (merge_prefix_sublist (g::G) W v u (by omega))
termination_by G.length+W.length
decreasing_by all_goals simp_wf <;> omega
theorem sorted_sublist_get {xs ys : List Int} (hsub:xs.Sublist ys)
    (hs:ys.Pairwise (·≤·)) (i:Nat) (hi:i<xs.length) :
    ys[i]'(by have h := hsub.length_le; omega) ≤ xs[i] := by
  induction hsub generalizing i with
  | slnil => simp at hi
  | @cons x y a h ih =>
    have hp := List.pairwise_cons.mp hs
    have hlen := h.length_le
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      exact hp.1 x[0] (h.subset (List.getElem_mem hi))
    | succ i =>
      simp only [List.getElem_cons_succ]
      have h1 : y[i] ≤ y[i+1] := List.pairwise_iff_getElem.mp hp.2 i (i+1) (by omega) (by omega) (by omega)
      have h2 := ih hp.2 (i+1) hi
      exact Int.le_trans h1 h2
  | @cons₂ x y a h ih =>
    have hp := List.pairwise_cons.mp hs
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact ih hp.2 i (by simp at hi; omega)
theorem sorted_sublist_rank (R:Int) {xs ys:List Int} (hsub:xs.Sublist ys)
    (hR:0≤R) (hY:∀ v∈ys,-R≤v∧v≤R) (hs:ys.Pairwise (·≤·)) (p:Int) :
    rank R ys p ≤ rank R xs p := by
  have hlen := hsub.length_le
  by_cases hn:p<0
  · simp [rank,hn]
  · by_cases hh:(xs.length:Int)≤p
    · rw [show rank R xs p=R by simp [rank,hn,hh]]
      exact (rank_bounds R ys hR hY p).2
    · have h1:p.toNat<xs.length := by omega
      have h2:p.toNat<ys.length := by omega
      simp [rank,hn,hh,show ¬ (ys.length:Int)≤p by omega,List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2]
      exact sorted_sublist_get hsub hs p.toNat h1
theorem project_slope_mono (R:Int) (G W:List Int) (hR:0≤R)
    (hG:∀ v∈G,-R≤v∧v≤R) (hW:∀ v∈W,-R≤v∧v≤R)
    (hsG:G.Pairwise (·≤·)) (hsW:W.Pairwise (·≤·)) (s:Int) (v u:Nat)
    (hv:v≤u) (hu:u≤W.length) :
    (project R G W (s+1) u).1-(project R G W s u).1 ≤
      (project R G W (s+1) v).1-(project R G W s v).1 := by
  have hv' : v≤W.length := by omega
  rw [project_as_merge R G W hR hG hW hsG hsW (s+1) u hu,
      project_as_merge R G W hR hG hW hsG hsW s u hu,
      project_as_merge R G W hR hG hW hsG hsW (s+1) v hv',
      project_as_merge R G W hR hG hW hsG hsW s v hv']
  have h1 := price_slope R (sortedMerge G (W.take u)) s
  have h2 := price_slope R (sortedMerge G (W.take v)) s
  have h3 := sorted_sublist_rank R (merge_prefix_sublist G W v u hv) hR
    (sortedMerge_bound R G (W.take u) hG (fun z hz => hW z ((List.take_sublist u W).subset hz)))
    (sortedMerge_order G (W.take u) hsG hsW.take) s
  omega


end AFProject
#print axioms AFProject.old_sublist_merge
#print axioms AFProject.merge_prefix_sublist
#print axioms AFProject.sorted_sublist_get
#print axioms AFProject.sorted_sublist_rank
#print axioms AFProject.project_slope_mono