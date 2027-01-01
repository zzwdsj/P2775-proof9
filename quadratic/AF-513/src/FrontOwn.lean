import DonorNormal
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s v z x j a l c p : Nat} {A B : Holes} {Q : List ParkEntry}

variable {F G : List Wire} {u k U K : List Nat} {i : List Supply}

def loadFee (T : RootedTree) (s : Nat) (F : List Wire) (u k : List Nat) (i : List Supply) :=
  frontPrice T s F u k i + u.length + k.length

theorem FrontPlan.reorder (g : FrontPlan T s Q A F u k i)
    (f : F.Perm G) (r : u.Perm U) (d : k.Perm K) :
    FrontPlan T s Q A G U K i ∧ loadFee T s G U K i=loadFee T s F u k i := by
  have t := (r.append d).append (f.map Prod.snd)
  refine ⟨⟨((f.map Prod.fst).append_left i).nodup_iff.mp g.distinct,
    ⟨t.nodup_iff.mp g.tasks.1,fun y => t.mem_iff.symm.trans (g.tasks.2 y)⟩,
    fun e h => g.pair e (f.mem_iff.mpr h),g.borrow,
    fun y h => g.waitFor y (d.mem_iff.mpr h)⟩,?_⟩
  unfold loadFee frontPrice weight
  rw [travel_perm T f,weight_perm r,weight_perm d,r.length_eq,d.length_eq]
#print axioms FrontPlan.reorder
theorem own_rebuild (free : A x=true) (pos : 0<level T s x)
    (fresh : (false,x) ∉ i ++ F.map Prod.fst)
    (tasks : Covers (Tasks T s Q) (x :: ((u++k) ++ F.map Prod.snd)))
    (pair : ∀ e∈F, FromFront T s Q A e.1 e.2)
    (borrow : ∀ b∈i, Lender T s A b) (wait : ∀ y∈k, Delayed T s Q y) 
    (nd : (i ++ F.map Prod.fst).Nodup) :
    FrontPlan T s Q A (Own x::F) u k i ∧
      loadFee T s (Own x::F) u k i=loadFee T s F u k i := by
  have src := List.perm_middle (a:=(false,x)) (l₁:=i) (l₂:=F.map Prod.fst)
  have dst := List.perm_middle (a:=x) (l₁:=u++k) (l₂:=F.map Prod.snd)
  refine ⟨⟨src.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh,nd⟩),
    ⟨dst.nodup_iff.mpr tasks.1,fun y => dst.mem_iff.trans (tasks.2 y)⟩,?_,borrow,wait⟩,?_⟩
  · intro e h
    rcases List.mem_cons.mp h with rfl|m
    · exact ⟨pos,free,pos⟩
    · exact pair e m
  · simp [loadFee,frontPrice,travel,spanFee,Own,CutTree.distance,dist_diag]
#print axioms own_rebuild
theorem FrontPlan.reduce_unused (g : FrontPlan T s Q A F u k i)
    (va : ValidHoles T.cutTree A) (free : A x=true) (pos : 0<level T s x)
    (tx : Tasks T s Q x) (fresh : (false,x) ∉ i ++ F.map Prod.fst) :
    ∃ G U K, FrontPlan T s Q A G U K i ∧ U.length≤u.length ∧ K.length≤k.length ∧
      loadFee T s G U K i < loadFee T s F u k i := by
  have m := (g.tasks.2 x).mpr tx
  simp only [List.mem_append] at m
  rcases m with (h|h)|h
  · obtain ⟨R,pf⟩ := pull_front h
    obtain ⟨r,e⟩ := g.reorder (.refl _) pf (.refl _)
    obtain ⟨o,eq⟩ := own_rebuild free pos fresh (u:=R) (k:=k) r.tasks r.pair r.borrow r.waitFor r.distinct
    refine ⟨_,_,_,o,?_,Nat.le_refl _,?_⟩
    · rw [pf.length_eq,List.length_cons]; omega
    · rw [eq,← e]
      simp only [loadFee,frontPrice,weight,List.map_cons,List.sum_cons,List.length_cons]
      omega
  · obtain ⟨R,pf⟩ := pull_front h
    obtain ⟨r,e⟩ := g.reorder (.refl _) (.refl _) pf
    have pm := (List.perm_middle (a:=x) (l₁:=u) (l₂:=R)).append_right (F.map Prod.snd)
    obtain ⟨o,eq⟩ := own_rebuild free pos fresh (u:=u) (k:=R)
      ⟨pm.nodup_iff.mp r.tasks.1,fun y => pm.mem_iff.symm.trans (r.tasks.2 y)⟩
      r.pair r.borrow (fun y m => r.waitFor y (.tail _ m)) r.distinct
    refine ⟨_,_,_,o,Nat.le_refl _,?_,?_⟩
    · rw [pf.length_eq,List.length_cons]; omega
    · rw [eq,← e]
      simp only [loadFee,frontPrice,weight,List.map_cons,List.sum_cons,List.length_cons]
      omega
  · obtain ⟨⟨⟨b,y⟩,w⟩,hw,eq⟩ := List.mem_map.mp h
    change w=x at eq
    subst w
    obtain ⟨R,pf⟩ := pull_front hw
    obtain ⟨r,e⟩ := g.reorder pf (.refl _) (.refl _)
    have pm := List.perm_middle (a:=x) (l₁:=u++k) (l₂:=R.map Prod.snd)
    have sub : List.Sublist (i ++ R.map Prod.fst) (i ++ (((b,y),x)::R).map Prod.fst) :=
      (List.Sublist.cons _ (List.Sublist.refl _)).append_left _
    have absent : (false,x) ∉ i ++ (((b,y),x)::R).map Prod.fst :=
      fun h => fresh (((pf.map Prod.fst).append_left i).mem_iff.mpr h)
    obtain ⟨o,eq'⟩ := own_rebuild free pos (fun h => absent (sub.subset h)) (u:=u) (k:=k) (F:=R)
      ⟨pm.nodup_iff.mp r.tasks.1,fun t => pm.mem_iff.symm.trans (r.tasks.2 t)⟩
      (fun q m => r.pair q (.tail _ m)) r.borrow r.waitFor (r.distinct.sublist sub)
    have cost : 0<T.cutTree.distance y x := by
      have send := (g.pair _ hw).2
      cases b with
      | false =>
        apply sep_valid (T:=T.cutTree) (va _ send.1) (va _ free)
        intro ey
        change y=x at ey
        subst y
        exact absent (List.mem_append_right _ (.head _))
      | true =>
        obtain ⟨j,_,lo,hi⟩ := send.2
        change level T s y<j at lo
        change j<level T s x at hi
        by_cases zero : T.cutTree.distance y x=0
        · unfold level P2775Tree.project at lo hi
          have h1 := dist_triangle T.cutTree.cuts s y x
          have h2 := dist_triangle T.cutTree.cuts s x y
          have h3 := dist_triangle T.cutTree.cuts (ascent T s (T.dep s)) y x
          have h4 := dist_triangle T.cutTree.cuts (ascent T s (T.dep s)) x y
          unfold CutTree.distance at zero
          rw [dist_symm _ x y] at h2 h4
          omega
        · omega
    refine ⟨_,_,_,o,Nat.le_refl _,Nat.le_refl _,?_⟩
    rw [eq',← e]
    simp only [loadFee,frontPrice,travel,List.map_cons,List.sum_cons,spanFee]
    omega
#print axioms FrontPlan.reduce_unused
def Selected (T : RootedTree) (s : Nat) (Q : List ParkEntry) (A : Holes)
    (F : List Wire) (i : List Supply) :=
  ∀ x, A x=true → 0<level T s x → Tasks T s Q x → (false,x) ∈ i ++ F.map Prod.fst

theorem FrontPlan.select_all (g : FrontPlan T s Q A F u k i)
    (va : ValidHoles T.cutTree A) :
    ∃ G U K, FrontPlan T s Q A G U K i ∧ Selected T s Q A G i ∧
      U.length≤u.length ∧ K.length≤k.length ∧
      loadFee T s G U K i ≤ loadFee T s F u k i := by
  generalize e : loadFee T s F u k i=d
  induction d using Nat.strongRecOn generalizing F u k with
  | ind d ih =>
    by_cases sel : Selected T s Q A F i
    · exact ⟨_,_,_,g,sel,Nat.le_refl _,Nat.le_refl _,by omega⟩
    obtain ⟨x,h⟩ := Classical.not_forall.mp sel
    simp only [Classical.not_imp] at h
    obtain ⟨G,U,K,pf,hu,hk,lt⟩ := g.reduce_unused va h.1 h.2.1 h.2.2.1 h.2.2.2
    obtain ⟨R,M,N,r,t,b,c,l⟩ := ih _ (show loadFee T s G U K i<d by omega) pf rfl
    exact ⟨R,M,N,r,t,by omega,by omega,by omega⟩
#print axioms FrontPlan.select_all
end P2775Temporal
