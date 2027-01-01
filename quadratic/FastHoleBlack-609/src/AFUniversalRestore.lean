import AFUniversalCap
import TeachingOptFilter
namespace AFUniversalRestore
open P2775Temporal P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open P2775Temporal.Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}
variable {M R D L : PairList Nat} {u k Y X Z : List Nat} {F : List Wire} {b : List Supply} {c : Nat}
variable {P : List Pulse} {q : Pulse} {es:List Receipt} {e:Receipt} {l:Nat}
theorem matrix_plan_exact (g : Matrix T s Q E u k c M R Y) :
    ∃ F b, FrontPlan T s Q E F u k b ∧ b.length=c ∧
      (∀ x, x∈src M ↔ (false,x)∈b++F.map Prod.fst) ∧
      (∀ x, (true,x)∈F.map Prod.fst ↔ x∈src R) ∧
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
  refine ⟨_,_,block_matrix.mpr h,by rw [List.length_map,len],?_,?_,?_⟩
  · intro x
    rw [sm.mem_iff,block_sources (T.par s)]
    simp
  · intro x
    rw [List.map_append,(tag_lists _ _).1,(tag_lists _ _).1]
    simp
  · rw [block_price,matrixPrice,matrixPrice,cost_perm _ pm]


theorem build_initial_exact (vs : T.valid s) (ns : s≠T.root) (pk : Good T s Q)
    (initND : (src D++X).Nodup) (stock : ∀ x∈src D++X, E x=true ∧ 0<level T s x)
    (targets : (dst D++Z).Perm (List.replicate c (T.par s)++Y))
    (relND : (src R).Nodup)
    (release : ∀ e∈R, Tasks T s Q e.1 ∧ 0<level T s e.1 ∧
      ∃ j∈layers Q, level T s e.1<j ∧ j<level T s e.2)
    (cover : Covers (Tasks T s Q) ((u++k)++(Y++dst R)))
    (waitFor : ∀ x∈k, Delayed T s Q x)
    (len : X.length=Z.length) (agree : ∀ e∈D, level T s e.1=level T s e.2)
    (direct : ∀ e∈D, T.cutTree.distance e.1 e.2+2=radial T s e.1+radial T s e.2) :
    let B := entered (T.par s) u k R
    ∃ F b, FrontPlan T s Q E F u k b ∧ b.length=c ∧
      (∀ x, x∈src D++X ↔ (false,x)∈b++F.map Prod.fst) ∧
      (∀ x, (true,x)∈F.map Prod.fst ↔ x∈src R) ∧
      frontPrice T s F u k b+2*D.length ≤
        estimate T s (src D++X) (dst D++Z)+estimate T s (src B) (dst B) := by
  have pos : OnAxis T s Z := by
    intro z m
    rcases List.mem_append.mp (targets.mem_iff.mp (List.mem_append_right _ m)) with h|h
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
      have l : level T s (T.par s)=1 :=
        (center_level vs (i:=1) (by have := T.depth_step _ vs ns; omega)).1
      omega
    · have t := (cover.2 z).mp (List.mem_append_right _ (List.mem_append_left _ h))
      exact task_vertex_positive (ascent_spine vs) pk t
  obtain ⟨M,sm,dm,_,price⟩ := tree_match vs
    (fun x m => (stock x (List.mem_append_right _ m)).2) pos len agree direct
  have a : (src (D++M)).Perm (src D++X) := by
    rw [src,List.map_append]; exact sm.append_left _
  have b : (dst (D++M)).Perm (dst D++Z) := by
    rw [dst,List.map_append]; exact dm.append_left _
  have g : Matrix T s Q E u k c (D++M) R Y :=
    ⟨a.nodup_iff.mpr initND,fun x m => stock x (a.mem_iff.mp m),b.trans targets,
      relND,release,cover,waitFor⟩
  obtain ⟨F,I,p,l,e,rel,h⟩ := matrix_plan_exact g
  dsimp only
  refine ⟨F,I,p,l,fun x => a.mem_iff.symm.trans (e x),rel,?_⟩
  rw [h,g.forward vs ns pk,cost_append]
  omega


theorem schedule_build_exact (h : Schedule T s Q P Y) (vs : T.valid s) (ns : s≠T.root)
    (cnt : Counts a l P) {X Z : List Nat}
    (initND : (src D++X).Nodup) (stock : ∀ x∈src D++X, E x=true ∧ 0<level T s x)
    (targets : (dst D++Z).Perm (List.replicate c (T.par s)++Y))
    (len : X.length=Z.length) (agree : ∀ e∈D, level T s e.1=level T s e.2)
    (direct : ∀ e∈D, T.cutTree.distance e.1 e.2+2=radial T s e.1+radial T s e.2) :
    ∃ F u k b, FrontPlan T s Q E F u k b ∧
      u.length=a ∧ k.length=l ∧ b.length=c ∧
      (∀ x, x∈src D++X ↔ (false,x)∈b++F.map Prod.fst) ∧
      (∀ x, (true,x)∈F.map Prod.fst ↔ x∈P.flatMap Pulse.emit) ∧
      frontPrice T s F u k b+2*D.length ≤
        estimate T s (src D++X) (List.replicate c (T.par s)++Y)+releaseBill T s P a l := by
  obtain ⟨u,k,R,rfl,rfl,g⟩ := cnt.realize h.ordered h.pos
  have t := (swap_tasks Y u k R).trans (g.tasks.append_left Y)
  have sv (e : Nat×Nat) (m : e∈R) : Tasks T s Q e.1 :=
    h.real e.1 (g.sources.mem_iff.mp (List.mem_map.mpr ⟨_,m,rfl⟩))
  obtain ⟨F,b,p,hb,q,rel,bill⟩ := build_initial_exact vs ns h.good initND stock targets
    (g.sources.nodup_iff.mpr h.unique)
    (fun e m => ⟨sv e m,task_vertex_positive (ascent_spine vs) h.good (sv e m),
      h.sync.gate.mp (g.strict e m)⟩)
    (u:=u) (k:=k) ⟨t.nodup_iff.mpr h.cover.1,fun x => t.mem_iff.trans (h.cover.2 x)⟩
    (fun x m => h.sync.gate.mp (g.wait x m)) len agree direct
  rw [release_eq T s g.sources g.tasks,estimate_perm T s (.refl _) targets] at bill
  exact ⟨_,_,_,_,p,rfl,rfl,hb,q,fun x=>(rel x).trans g.sources.mem_iff,bill⟩


theorem replay_restore_exact (g : Replay T s A t (rows T s A) es n)
    (vs : T.valid s) (ns : s≠T.root) (off : ArithmeticOffer T s A t d)
    (h : Schedule T s Q P Y) (link : es.map receiptKey=P.map pulseKey)
    (task : ∀ e∈es, atLevel (level T s) Y e.layer.idx + e.pick.x=1+e.pick.stop)
    (stops : parks es=Q.length)
    (demand : weight (radial T s) Y + weight (radial T s) (P.flatMap Pulse.use)=Q.length)
    (emit : weight (radial T s) (P.flatMap Pulse.emit)=tips es)
    {D : PairList Nat} {X Z : List Nat}
    (supply : (es.flatMap Receipt.supply).Perm (src D++X))
    (targets : (dst D++Z).Perm (List.replicate t.b.natAbs (T.par s)++Y))
    (amount : D.length=saved es)
    (agree : ∀ e∈D, level T s e.1=level T s e.2)
    (direct : ∀ e∈D, T.cutTree.distance e.1 e.2+2=radial T s e.1+radial T s e.2) :
    ∃ E debitFee F u k b, Donate T s A t.need E debitFee ∧ Good T s Q ∧ t.b≤0 ∧
      FrontPlan T s Q E F u k b ∧ u.length=t.a ∧ k.length=t.l ∧ b.length=t.b.natAbs ∧
      (∀ x, (true,x)∈F.map Prod.fst↔x∈P.flatMap Pulse.emit) ∧
      debitFee+2*Q.length+frontPrice T s F u k b≤n := by
  obtain ⟨neg,blocked⟩ := offer_debit off
  obtain ⟨E,debit,nd,stock⟩ := g.debit blocked
  obtain ⟨counts,len,_⟩ := g.scheduled vs ns neg h link task
  have size : X.length=Z.length := by
    have a := supply.length_eq
    have b := targets.length_eq
    simp only [src,dst,List.length_append,List.length_replicate,List.length_map] at a b
    omega
  obtain ⟨F,u,k,b,p,lu,lk,lb,_,rel,bill⟩ := schedule_build_exact h vs ns counts (supply.nodup_iff.mp nd)
    (fun x m => stock x (supply.mem_iff.mpr m)) targets size agree direct
  have amt := g.expense vs ns neg h link task stops demand emit
  dsimp only at amt
  rw [estimate_perm T s supply (.refl _)] at amt
  refine ⟨E,_,F,u,k,b,debit,h.good,neg,p,lu,lk,lb,rel,?_⟩
  omega


#print axioms matrix_plan_exact
#print axioms build_initial_exact
#print axioms schedule_build_exact
#print axioms replay_restore_exact
end AFUniversalRestore

