import FrontMatrix
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

variable {M R : PairList Nat} {u k Y X : List Nat} {F : List Wire} {b : List Supply} {c : Nat}

theorem block_sources (w : Nat) (X : List Nat) (M R : PairList Nat) :
    X.map (Prod.mk false) ++ (tagged false M ++ tagged true R).map Prod.fst =
      (src (anchors w X ++ M)).map (Prod.mk false) ++ (src R).map (Prod.mk true) := by
  have e : src (anchors w X ++ M)=X++src M := by
    rw [src,List.map_append]; rw [show (anchors w X).map Prod.fst=X from (loan_lists _ _).1]; rfl
  rw [e,List.map_append,(tag_lists _ _).1,(tag_lists _ _).1,List.map_append,List.append_assoc]
#print axioms block_sources

theorem block_price (T : RootedTree) (s : Nat) (u k X : List Nat) (M R : PairList Nat) :
    frontPrice T s (tagged false M++tagged true R) u k (X.map (Prod.mk false)) =
      matrixPrice T s u k (anchors (T.par s) X++M) R := by
  rw [frontPrice,matrixPrice,travel_append,tag_price,tag_price,cost_append,loan_price]
  omega
#print axioms block_price

theorem block_matrix :
    FrontPlan T s Q E (tagged false M++tagged true R) u k (X.map (Prod.mk false)) ↔
      Matrix T s Q E u k X.length (anchors (T.par s) X++M) R (dst M) := by
  have se : src (anchors (T.par s) X++M)=X++src M := by
    rw [src,List.map_append]
    exact congrArg (· ++ src M) (loan_lists _ _).1
  have de : dst (anchors (T.par s) X++M)=List.replicate X.length (T.par s)++dst M := by
    rw [dst,List.map_append]
    exact congrArg (· ++ dst M) (loan_lists _ _).2
  have tags : (tagged false M++tagged true R).map Prod.snd=dst M++dst R := by
    rw [List.map_append,(tag_lists _ _).2,(tag_lists _ _).2]
  constructor
  · intro g
    have nd := g.distinct
    rw [block_sources (T.par s),origin_nd] at nd
    refine ⟨nd.1,?_,de ▸ List.Perm.refl _,nd.2,?_,by rw [← tags]; exact g.tasks,g.waitFor⟩
    · intro x mx
      apply plan_source g
      rw [block_sources (T.par s)]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_,mx,rfl⟩)
    · intro e h
      have he : ((true,e.1),e.2)∈tagged false M++tagged true R :=
        List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)
      obtain ⟨pos,hg⟩ := g.pair _ he
      change 0<level T s e.1 at pos
      simp only [CanSend,ite_true] at hg
      exact ⟨hg.1.resolve_left (fun a => a.2 pos),pos,hg.2⟩
  · intro g
    have stock := g.stock
    rw [se] at stock
    refine ⟨by rw [block_sources (T.par s),origin_nd]; exact ⟨g.initND,g.relND⟩,
      by rw [tags]; exact g.cover,?_,?_,g.waitFor⟩
    · intro e me
      rcases List.mem_append.mp me with h|h
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
        have a := stock q.1 (List.mem_append_right _ (List.mem_map.mpr ⟨_,hq,rfl⟩))
        exact ⟨a.2,a⟩
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
        obtain ⟨task,pos,time⟩ := g.release q hq
        exact ⟨pos,Or.inr task,time⟩
    · intro a m
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      exact ⟨rfl,stock _ (List.mem_append_left _ hx)⟩
#print axioms block_matrix

theorem plan_matrix (g : FrontPlan T s Q E F u k b) :
    ∃ M R Y, Matrix T s Q E u k b.length M R Y ∧
      (∀ x, x∈src M ↔ (false,x)∈b++F.map Prod.fst) ∧
      frontPrice T s F u k b=matrixPrice T s u k M R := by
  obtain ⟨L,R,perm⟩ := split_tags F
  obtain ⟨p,e⟩ := g.reorder perm (.refl _) (.refl _)
  let X := b.map Prod.snd
  have eq : b=X.map (Prod.mk false) := by
    simp only [X,List.map_map]
    calc
      b = b.map id := by simp
      _ = b.map (Prod.mk false ∘ Prod.snd) := by
        apply List.map_inj_left.mpr
        intro x hx
        exact Prod.ext (g.borrow _ hx).1 rfl
  have len : b.length=X.length := (List.length_map _).symm
  rw [eq] at p
  refine ⟨_,_,_,len.symm ▸ block_matrix.mp p,?_,?_⟩
  · intro x
    rw [((perm.map Prod.fst).append_left b).mem_iff,eq,block_sources (T.par s)]
    simp
  · unfold loadFee at e
    have same : frontPrice T s F u k b=frontPrice T s (tagged false L++tagged true R) u k b := by omega
    rw [same,eq,block_price]
#print axioms plan_matrix

theorem Matrix.plan (g : Matrix T s Q E u k c M R Y) :
    ∃ F b, FrontPlan T s Q E F u k b ∧ b.length=c ∧
      (∀ x, x∈src M ↔ (false,x)∈b++F.map Prod.fst) ∧
      frontPrice T s F u k b=matrixPrice T s u k M R := by
  obtain ⟨X,L,len,pm,py⟩ := peel_anchors g.targets
  have sm : (src M).Perm (src (anchors (T.par s) X++L)) := pm.map Prod.fst
  have tm := (py.append_right (dst R)).append_left (u++k)
  have h : Matrix T s Q E u k X.length (anchors (T.par s) X++L) R (dst L) := by
    refine ⟨sm.nodup_iff.mp g.initND,fun x m => g.stock x (sm.mem_iff.mpr m),?_,
      g.relND,g.release,⟨tm.nodup_iff.mpr g.cover.1,fun z => tm.mem_iff.trans (g.cover.2 z)⟩,
      g.waitFor⟩
    rw [dst,List.map_append,show (anchors (T.par s) X).map Prod.snd=_ from (loan_lists _ _).2]
    exact .refl _
  refine ⟨_,_,block_matrix.mpr h,by rw [List.length_map,len],?_,?_⟩
  · intro x
    rw [sm.mem_iff,block_sources (T.par s)]
    simp
  · rw [block_price,matrixPrice,matrixPrice,cost_perm _ pm]
#print axioms Matrix.plan

end Scan
end P2775Temporal
