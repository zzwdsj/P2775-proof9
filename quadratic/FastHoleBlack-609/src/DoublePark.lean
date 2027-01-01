import SinglePark
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual
variable {T : RootedTree}
variable {u a z : Nat} {P : List ParkEntry} {E H : Holes} {b : PairList Nat} {G : List Event}

-- A source inside the second branch can pay for clearing its root
-- and for serving its old target from the first root.
theorem redirect_price (vu : T.valid u) (ne : u≠T.root)
    (va : T.valid a) (ca : Child T.par T.root u a)
    (vz : T.valid z) (cz : Child T.par T.root u z)
    {x v} (hx : Branch T.cutTree.cuts u z x) (hv : 0<level T u v) :
    T.cutTree.distance x z + T.cutTree.distance a v = T.cutTree.distance x v := by
  have hz := child_edge T vu vz cz
  have h := branch_distance T.cutTree.compatible hz.2.2 hx (forward_outside vu ne vz cz hv)
  rw [(child_metric vu ne va ca).2 v hv]
  unfold CutTree.distance
  rw [h,dist_symm _ x z]
  unfold Branch at hx
  omega


theorem choose_redirect (q : PairList Nat) (uz : T.cutTree.edge u z)
    (someZ : ∃ x∈src q, Branch T.cutTree.cuts u z x) (nd : (src q).Nodup) :
    ∃ x v r, q.Perm ((x,v)::r) ∧ Branch T.cutTree.cuts u z x ∧ z∉src r := by
  by_cases h : z∈src q
  · obtain ⟨v,r,hp⟩ := pull_src h
    exact ⟨z,v,r,hp,branch_self uz.2.2,
      (List.nodup_cons.mp ((hp.map Prod.fst).nodup_iff.mp nd)).1⟩
  obtain ⟨x,hx,bx⟩ := someZ
  obtain ⟨v,r,hp⟩ := pull_src hx
  exact ⟨x,v,r,hp,bx,fun hz => h ((hp.map Prod.fst).mem_iff.mpr (.tail _ hz))⟩


structure Batch (T : RootedTree) (u a : Nat) (p : PairList Nat) : Prop where
  ns : (src p).Nodup
  nd : (dst p).Nodup
  outS : ∀ x∈src p, Outside T u a x
  outD : ∀ x∈dst p, Outside T u a x
  valid : ∀ x∈dst p, T.valid x
  noU : u∉src p

theorem two_batches (vu : T.valid u) (ne : u≠T.root)
    (va : T.valid a) (ca : Child T.par T.root u a)
    (vz : T.valid z) (cz : Child T.par T.root u z)
    (ve : ValidHoles T.cutTree E) (ea : E a=true) (eu : E u=true) (ep : E (T.par u)=true)
    {p q} (first : Batch T u a p) (second : Batch T u z q)
    (ready : ∀ x∈src p, E x=true) (other : ∀ x∈src q, E x=true ∧ x∉src p)
    (clear : z∈dst p) :
    ∃ F k, Primitive T.cutTree k [u,a,u,z,u] ⟨T.par u,E⟩ ⟨u,F⟩ ∧
      k ≤ cost T.cutTree.distance p + cost T.cutTree.distance q ∧
      F u=true ∧ F z=true ∧ (∀ x∈dst q, F x=true) ∧
      ∀ x, (x∈dst p ∨ (E x=true ∧ x∉src p)) → x∉src q → F x=true := by
  obtain ⟨H,i,run,fee,done,keep⟩ := park_exchange vu va ca p first.ns first.nd ve
    ready first.outS first.outD first.valid
  have vh := (primitive_valid_final run va ve).2
  have ua := child_edge T vu va ca
  have uz := child_edge T vu vz cz
  have hu := keep u eu first.noU
  have ha := keep a ea (fun h => first.outS a h (branch_self ua.2.2))
  have hz := done z clear
  obtain ⟨F,j,run',fee',done',keep'⟩ := park_exchange vu vz cz q second.ns second.nd vh
    (fun x h => keep x (other x h).1 (other x h).2) second.outS second.outD second.valid
  have fu := keep' u hu second.noU
  have fz := keep' z hz (fun h => second.outS z h (branch_self uz.2.2))
  have pu := child_edge T (T.parent_mem _ vu ne) vu
    (show Child T.par T.root (T.par u) u from ⟨ne,rfl⟩)
  have back : Primitive T.cutTree 0 [u] ⟨z,F⟩ ⟨u,F⟩ :=
    .robot (CutTree.edge_symm uz) fz fu (.nil _)
  have last : Primitive T.cutTree j [u,z,u] ⟨a,H⟩ ⟨u,F⟩ :=
    .robot (CutTree.edge_symm ua) ha hu (.robot uz hu hz (by simpa using run'.append back))
  exact ⟨F,i+j,.robot pu ep eu (.robot ua eu ea (run.append last)),by omega,fu,fz,done',
    fun x h => keep' x (h.elim (done x) (fun hh => keep x hh.1 hh.2))⟩


structure Reduced (T : RootedTree) (u a : Nat) (E : Holes) (b q : PairList Nat) : Prop where
  well : Well q
  ready : ∀ x∈src q, E x=true ∧ x≠u ∧ x≠a
  target : ∀ x∈dst q, T.valid x ∧ 0<level T u x
  cover : ∀ x∈dst (early u a b), 0<level T u x ∧
    (x∈dst q ∨ (E x=true ∧ x∉src q))
  fee : cost T.cutTree.distance q ≤ cost T.cutTree.distance (early u a b)

theorem reduce_early (S : SplitRoute T u P E a b G) (vu : T.valid u)
    (vp : ValidParks T.cutTree (ascent T u) (T.dep u) 0 P)
    (vz : T.valid z) (cz : Child T.par T.root u z) (ne : u≠T.root)
    (used : ∃ x∈src (early u a b), Branch T.cutTree.cuts u z x) :
    ∃ q, Reduced T u a E b q ∧ ∃ x∈src q, Branch T.cutTree.cuts u z x := by
  obtain ⟨ns,nd,ready,task⟩ := early_facts S
  obtain ⟨q,s,t,hs,ht,fee⟩ := prune_common T.cutTree.distance (dist_diag T.cutTree.cuts)
    (dist_triangle T.cutTree.cuts) _ ns nd
  have pos : ∀ x∈dst (early u a b), 0<level T u x :=
    fun x h => task_vertex_positive (ascent_spine vu) vp (task x h)
  refine ⟨q,⟨⟨s,t,fun x hx hx' => ((hs x).mp hx).2 ((ht x).mp hx').1⟩,
    fun x h => ready x ((hs x).mp h).1,?_,?_,fee⟩,?_⟩
  · intro x h
    have hx := ((ht x).mp h).1
    exact ⟨task_vertex_valid (ascent_spine vu) vp (task x hx),pos x hx⟩
  · intro x h
    refine ⟨pos x h,?_⟩
    by_cases hx : x∈src (early u a b)
    · exact .inr ⟨(ready x hx).1,fun he => ((hs x).mp he).2 h⟩
    exact .inl ((ht x).mpr ⟨h,hx⟩)
  · obtain ⟨x,hx,br⟩ := used
    exact ⟨x,(hs x).mpr ⟨hx,fun h => forward_outside vu ne vz cz (pos x h) br⟩,br⟩


theorem Reduced.perm {q r} (h : Reduced T u a E b q) (p : q.Perm r) :
    Reduced T u a E b r := by
  have s := p.map Prod.fst
  have t := p.map Prod.snd
  refine ⟨⟨s.nodup_iff.mp h.well.sources,t.nodup_iff.mp h.well.targets,
    fun x hx hy => h.well.disjoint x (s.mem_iff.mpr hx) (t.mem_iff.mpr hy)⟩,
    fun x hx => h.ready x (s.mem_iff.mpr hx),fun x hx => h.target x (t.mem_iff.mpr hx),
    ?_,by rw [← cost_perm _ p]; exact h.fee⟩
  intro x hx
  obtain ⟨pos,alt⟩ := h.cover x hx
  exact ⟨pos,alt.imp t.mem_iff.mp (fun hh => ⟨hh.1,fun hs => hh.2 (s.mem_iff.mpr hs)⟩)⟩


theorem redirected_batches (vu : T.valid u) (ne : u≠T.root)
    (va : T.valid a) (ca : Child T.par T.root u a)
    (vz : T.valid z) (cz : Child T.par T.root u z) (az : a≠z)
    (ve : ValidHoles T.cutTree E) (ea : E a=true) (eu : E u=true) (ep : E (T.par u)=true)
    {x v : Nat} {R L : PairList Nat} (red : Reduced T u a E b ((x,v)::(R++L)))
    (bx : Branch T.cutTree.cuts u z x)
    (outR : ∀ y∈src R, Outside T u a y)
    (outL : ∀ y∈src L, Outside T u z y) :
    Nonempty (Prepared T u a E b) := by
  have ua := child_edge T vu va ca
  have uz := child_edge T vu vz cz
  have dis := branch_disjoint T.cutTree.compatible uz.2.2 ua.2.2
    (sep_valid (T:=T.cutTree) vz va az.symm)
  have ax := dis x bx
  have za := dis z (branch_self uz.2.2)
  have aa : Outside T u z a := fun h => dis a h (branch_self ua.2.2)
  have ns := red.well.sources
  have nd := red.well.targets
  have ready := red.ready
  have tgt := red.target
  have avoid := red.well.disjoint
  have cov := red.cover
  simp only [src,dst,List.map_cons,List.map_append,List.mem_cons,List.mem_append,
    List.nodup_cons,List.Nodup,List.pairwise_cons,List.pairwise_append] at ns nd ready tgt avoid cov
  have sr : ∀ y∈src ((x,z)::R), E y=true ∧ y≠u ∧ y≠a := by
    intro y hy
    apply ready y
    exact (List.mem_cons.mp hy).imp_right Or.inl
  have sl : ∀ y∈src L, E y=true ∧ y≠u ∧ y≠a :=
    fun y h => ready y (.inr (.inr h))
  have tr : ∀ y∈dst R, T.valid y ∧ 0<level T u y :=
    fun y h => tgt y (.inr (.inl h))
  have tl : ∀ y∈dst ((a,v)::L), T.valid y ∧ 0<level T u y :=
    fun y h => tgt y ((List.mem_cons.mp h).imp_right Or.inr)
  have zero := (child_metric vu ne vz cz).1
  have first : Batch T u a ((x,z)::R) := by
    refine ⟨List.nodup_cons.mpr ⟨fun h => ns.1 x (by simp [h]) rfl,ns.2.1⟩,
      List.nodup_cons.mpr ⟨fun h => Nat.ne_of_gt (tr z h).2 zero,nd.2.1⟩,?_,?_,?_,
      fun h => (sr u h).2.1 rfl⟩
    · intro y h; rcases List.mem_cons.mp h with rfl|m
      · exact ax
      exact outR y m
    · intro y h; rcases List.mem_cons.mp h with rfl|m
      · exact za
      exact forward_outside vu ne va ca (tr y m).2
    · intro y h; rcases List.mem_cons.mp h with rfl|m
      · exact vz
      exact (tr y m).1
  have second : Batch T u z ((a,v)::L) := by
    refine ⟨List.nodup_cons.mpr ⟨fun h => (sl a h).2.2 rfl,ns.2.2.1⟩,
      List.nodup_cons.mpr ⟨fun h => nd.1 v (by simp [h]) rfl,nd.2.2.1⟩,?_,
      fun y h => forward_outside vu ne vz cz (tl y h).2,fun y h => (tl y h).1,?_⟩
    · intro y h; rcases List.mem_cons.mp h with rfl|m
      · exact aa
      exact outL y m
    · intro h; rcases List.mem_cons.mp h with eq|m
      · exact CutTree.edge_ne ua eq
      exact (sl u m).2.1 rfl
  have other : ∀ y∈src ((a,v)::L), E y=true ∧ y∉src ((x,z)::R) := by
    intro y h
    rcases List.mem_cons.mp h with eq|m
    · subst y; exact ⟨ea,fun h => (sr a h).2.2 rfl⟩
    refine ⟨(sl y m).1,?_⟩
    intro h
    rcases List.mem_cons.mp h with eq|hR
    · exact ns.1 y (.inr m) eq.symm
    exact ns.2.2.2 y hR y m rfl
  obtain ⟨F,k,run,fee,fu,fz,done,keep⟩ := two_batches vu ne va ca vz cz ve ea eu ep
    first second (fun y h => (sr y h).1) other (.head _)
  refine ⟨⟨z,cz,F,[a,u,z,u],k,.inr ⟨a,va,ca,az,rfl⟩,run,?_,fu,fz,?_⟩⟩
  · have price := redirect_price vu ne va ca vz cz bx (tgt v (.inl rfl)).2
    have bound := red.fee
    rw [cost,cost_append] at bound
    rw [cost,cost] at fee
    simp only [List.length_cons,List.length_nil]; omega
  · intro y hy
    obtain ⟨pos,alt⟩ := cov y hy
    have ya : y≠a := fun eq => Nat.ne_of_gt pos (eq.symm ▸ (child_metric vu ne va ca).1)
    rcases alt with (eq|hr|hl)|⟨ey,ny⟩
    · exact done y (List.mem_cons.mpr (.inl eq))
    · exact keep y (.inl (.tail _ hr)) (fun h => (List.mem_cons.mp h).elim ya
        (fun m => avoid y (.inr (.inr m)) (.inr (.inl hr))))
    · exact done y (.tail _ hl)
    · exact keep y (.inr ⟨ey,fun h => ny ((List.mem_cons.mp h).imp_right Or.inl)⟩)
        (fun h => (List.mem_cons.mp h).elim ya (fun m => ny (.inr (.inr m))))




theorem prepare_relaxed (S : SplitRoute T u P E a b G)
    (vu : T.valid u) (ne : u≠T.root) (ve : ValidHoles T.cutTree E)
    (ca : Child T.par T.root u a) (fork : ForkAt T u a)
    (vp : ValidParks T.cutTree (ascent T u) (T.dep u) 0 P)
    (ea : E a=true) (eu : E u=true) (ep : E (T.par u)=true) :
    Nonempty (Prepared T u a E b) := by
  classical
  have va : T.valid a := ve _ ea
  by_cases ha : ∀ x∈src (early u a b), Outside T u a x
  · exact single_park S vu ne ve ca va ca vp ea eu ep ha
  obtain ⟨z,vz,cz,za⟩ := fork
  by_cases hz : ∃ x∈src (early u a b), Branch T.cutTree.cuts u z x
  · obtain ⟨q,red,used⟩ := reduce_early S vu vp vz cz ne hz
    obtain ⟨x,v,r,perm,bx,_⟩ := choose_redirect q (child_edge T vu vz cz) used red.well.sources
    let f := fun e : Pair => decide (Outside T u a e.1)
    let R := r.filter f
    let L := r.filter (fun e => !f e)
    have pr : (R++L).Perm r := List.filter_append_perm f r
    apply redirected_batches vu ne va ca vz cz za.symm ve ea eu ep
      (red.perm (perm.trans (.cons (x,v) pr.symm))) bx
    · intro y h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact of_decide_eq_true (List.mem_filter.mp he).2
    · intro y h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      have hb : Branch T.cutTree.cuts u a e.1 := by
        simpa [L,f,Outside] using (List.mem_filter.mp he).2
      exact branch_disjoint T.cutTree.compatible (child_edge T vu va ca).2.2
        (child_edge T vu vz cz).2.2 (sep_valid (T:=T.cutTree) va vz za.symm) _ hb
  exact single_park S vu ne ve ca vz cz vp ea eu ep (fun x h br => hz ⟨x,h,br⟩)

#print axioms redirect_price
#print axioms two_batches
#print axioms redirected_batches
#print axioms prepare_relaxed
end P2775Temporal
