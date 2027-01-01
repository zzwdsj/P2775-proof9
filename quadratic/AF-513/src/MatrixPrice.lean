import MatrixPlan
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

variable {M R : PairList Nat} {u k Y X : List Nat} {c : Nat}

def entered (w : Nat) (u k : List Nat) (R : PairList Nat) : PairList Nat :=
  ((u++k).map fun z => (w,z))++R

theorem entered_price (T : RootedTree) (w : Nat) (u k : List Nat) (R : PairList Nat) :
    cost T.cutTree.distance (entered w u k R)=cost T.cutTree.distance R+
      weight (T.cutTree.distance w) u+weight (T.cutTree.distance w) k := by
  rw [entered,cost_append]
  have pay (l : List Nat) : cost T.cutTree.distance (l.map fun z => (w,z))=
      weight (T.cutTree.distance w) l := by
    induction l with
    | nil => rfl
    | cons z l ih => exact congrArg (_ + ·) ih
  rw [pay,weight_append]
  omega
#print axioms entered_price

theorem monotone_line (f : Nat → Nat) (h : ∀ e∈R, f e.1≤f e.2) (n : Nat) :
    cost (lineDist f n) R=lineBill f (src R) (dst R) n := by
  induction n with
  | zero =>
    clear h
    induction R with
    | nil => rfl
    | cons e R ih =>
      cases e
      simp [cost,lineDist,lineBill] at ih ⊢
      exact ih
  | succ n ih =>
    have dir : Directed (past f (n+1)) R := by
      intro a _ _ _ b mb lo hi
      have := h b mb
      simp only [past,decide_eq_true_eq,decide_eq_false_iff_not] at lo hi
      omega
    rw [line_succ,line_cost_step,ih,line_cut,dir.exact_cost]
#print axioms monotone_line

theorem exact_forward (vs : T.valid s)
    (ok : ∀ e∈R, 0<level T s e.1 ∧ level T s e.1≤level T s e.2 ∧
      (level T s e.1=level T s e.2 → e.1=ascent T s (level T s e.1))) :
    cost T.cutTree.distance R=estimate T s (src R) (dst R) := by
  rw [estimate,← monotone_line _ (fun e h => (ok e h).2.1)]
  induction R with
  | nil => rfl
  | cons e R ih =>
    obtain ⟨x,z⟩ := e
    have r := ih (fun q m => ok q (.tail _ m))
    obtain ⟨a,b,eq⟩ := ok _ (.head _)
    change 0<level T s x at a
    change level T s x ≤ level T s z at b
    have h : T.cutTree.distance x z=radial T s x+radial T s z+horizontal T s x z := by
      rw [horizontal_real vs a (Nat.lt_of_lt_of_le a b)]
      rcases Nat.eq_or_lt_of_le b with e|e
      · have same : x=ascent T s (level T s x) := eq e
        have zero : radial T s x=0 := by
          rw [same]
          exact (center_level vs (level_cap vs _)).2
        rw [zero,Nat.zero_add,e,net,Nat.sub_self,Nat.zero_add,Nat.add_zero]
        unfold radial
        rw [← e,← same]
      · exact axis_gap vs e
    unfold horizontal at h
    simp only [cost,weight,src,dst,List.map_cons,List.sum_cons] at r ⊢
    omega
#print axioms exact_forward

theorem Matrix.forward (g : Matrix T s Q E u k c M R Y) (vs : T.valid s)
    (ns : s≠T.root) (pk : Good T s Q) :
    let B := entered (T.par s) u k R
    matrixPrice T s u k M R=cost T.cutTree.distance M+estimate T s (src B) (dst B) := by
  have eq := exact_forward (R:=entered (T.par s) u k R) vs (by
    intro e he
    rcases List.mem_append.mp he with m|m
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
      have task := (g.cover.2 z).mp (List.mem_append_left _ hz)
      have a : 0<level T s z := task_vertex_positive (ascent_spine vs) pk task
      have w : level T s (T.par s)=1 :=
        (center_level vs (i:=1) (by have := T.depth_step _ vs ns; omega)).1
      simp only [w]
      exact ⟨by decide,a,fun _ => rfl⟩
    · obtain ⟨_,pos,j,_,lo,hi⟩ := g.release e m
      exact ⟨pos,by omega,fun h => by omega⟩)
  dsimp only
  rw [← eq,entered_price,matrixPrice]
  omega
#print axioms Matrix.forward

theorem Matrix.lower (g : Matrix T s Q E u k c M R Y) (vs : T.valid s)
    (ns : s≠T.root) (pk : Good T s Q) :
    let B := entered (T.par s) u k R
    estimate T s (src M) (dst M) + estimate T s (src B) (dst B) ≤
      matrixPrice T s u k M R + cost (rebate T s) M := by
  have targets : ∀ z∈dst M, 0<level T s z ∧ radial T s z≤1 := by
    intro z hz
    rcases List.mem_append.mp (g.targets.mem_iff.mp hz) with m|m
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp m
      obtain ⟨l,e⟩ := center_level vs (i:=1) (by have := T.depth_step _ vs ns; omega)
      change 0<level T s (ascent T s 1) ∧ radial T s (ascent T s 1)≤1
      rw [l,e]; decide
    · have t := (g.cover.2 z).mp (List.mem_append_right _ (List.mem_append_left _ m))
      exact ⟨task_vertex_positive (ascent_spine vs) pk t,task_tip vs pk t⟩
  have h := tree_lower vs (M:=M) (fun x m => (g.stock x m).2)
    (fun z m => (targets z m).1) (fun z m => (targets z m).2)
  dsimp only
  rw [g.forward vs ns pk]
  omega
#print axioms Matrix.lower

end Scan
end P2775Temporal
