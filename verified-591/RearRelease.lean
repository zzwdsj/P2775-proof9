import RearSpan
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}
variable (d : RearSpan T y s h A)
    (parks : ValidParks T.cutTree (ascent T y) (T.dep y) 0 P)

include d in
theorem RearSpan.center (lo : 0<i) (hi : i≤h) :
    Tasks T y P (ascent T y i) ∧ level T y (ascent T y i)=i ∧ A (ascent T y i)=true :=
  ⟨List.mem_append_left _ (mainRange_mem.mpr ⟨i,lo,by have := d.limit; omega,rfl⟩),
   spine_project (ascent_spine d.start) (Nat.le_trans hi d.limit),d.free i lo hi⟩

include d parks in
theorem RearSpan.layers_only (m : r∈layers P) (hi : r<h) : r=1 := by
  obtain ⟨⟨r,z⟩,he,rfl⟩ := List.mem_map.mp m
  have p : Parking T.cutTree (ascent T y) (T.dep y) r z := (parks.1 _ he).2
  change r<h at hi
  have lo := p.positive
  exact Nat.le_antisymm (Nat.le_of_not_lt (d.narrow r z p · hi)) lo

include d parks in
theorem RearSpan.rear_release (can : CanSend T y P A (true,x) v)
    (hi : level T y v ≤ h) :
    A x=true ∧ level T y x=0 ∧ 1∈layers P ∧ 1<level T y v := by
  change ((A x=true ∧ ¬0<level T y x) ∨ Tasks T y P x) ∧
    (∃ r∈layers P, level T y x<r ∧ r<level T y v) at can
  obtain ⟨src,r,m,lo,lt⟩ := can
  obtain rfl := d.layers_only parks m (by omega)
  have zero : level T y x=0 := by omega
  have ax := src.resolve_right fun t =>
    Nat.ne_of_gt (show 0<level T y x from task_vertex_positive (ascent_spine d.start) parks t) zero
  exact ⟨ax.1,zero,m,lt⟩

include d parks in
theorem RearSpan.low_task (task : Tasks T y P v) (low : level T y v ≤ 1) :
    v=ascent T y 1 ∨ (1,v)∈P := by
  rcases List.mem_append.mp task with main|side
  · obtain ⟨i,lo,hi,rfl⟩ := mainRange_mem.mp main
    have eq : level T y (ascent T y i)=i := spine_project (ascent_spine d.start) (by omega)
    exact .inl (congrArg _ (by omega : i=1))
  · obtain ⟨⟨r,z⟩,m,rfl⟩ := List.mem_map.mp side
    have p : Parking T.cutTree (ascent T y) (T.dep y) r z := (parks.1 _ m).2
    have eq : level T y z=r := parking_projection (ascent_spine d.start) p
    have := p.positive
    change level T y z ≤ 1 at low
    exact .inr (by rw [show 1=r by omega]; exact m)

theorem same_key {α β : Type} {f : α → β} {l : List α} {a b : α}
    (nd : (l.map f).Nodup) (ma : a∈l) (mb : b∈l) (eq : f a=f b) : a=b := by
  obtain ⟨R,p⟩ := pull_front ma
  rcases List.mem_cons.mp (p.mem_iff.mp mb) with e|h
  · exact e.symm
  · exact False.elim ((List.nodup_cons.mp ((p.map f).nodup_iff.mp nd)).1
      (List.mem_map.mpr ⟨b,h,eq.symm⟩))

def Loan (P : List ParkEntry) (L : List Wire) (x : Nat) :=
  ∃ q z, ((true,q),x)∈L ∧ ((false,x),z)∈L ∧ (1,z)∈P

include d parks in
theorem RearSpan.settle (g : Routing T y P A L) (lo : 0<i) (hi : i≤h)
    (uOwn : i≠1 → Own (ascent T y 1)∈L) :
    ∃ M, Routing T y P A M ∧ travel T M ≤ travel T L ∧
      (Own (ascent T y i)∈M ∨ Loan P M (ascent T y i)) ∧
      ∀ e∈L, e.1≠(false,ascent T y i) → e.2≠ascent T y i → e∈M := by
  obtain ⟨tx,eq,free⟩ := d.center (P:=P) lo hi
  obtain ⟨⟨flag,q⟩,m⟩ := g.pick tx
  have pos : 0<level T y (ascent T y i) := by omega
  cases flag with
  | false =>
    obtain ⟨M,a,le,own,pres⟩ := g.initial_self free pos m
    exact ⟨M,a,le,.inl own,pres⟩
  | true =>
    obtain ⟨aq,zero,one,lt⟩ := d.rear_release parks (v:=ascent T y i) (x:=q) (g.send _ m) (by omega)
    by_cases stop : ∃ z, ((false,ascent T y i),z)∈L ∧ (1,z)∈P
    · obtain ⟨z,mz,pz⟩ := stop
      exact ⟨L,g,Nat.le_refl _,.inr ⟨q,z,m,mz,pz⟩,fun e he _ _ => he⟩
    have redirect : ∀ v, ((false,ascent T y i),v)∈L → CanSend T y P A (true,q) v := by
      intro v hv
      have high : 1<level T y v := by
        apply Nat.lt_of_not_le
        intro low
        have tv := (g.cover v).mp (List.mem_map.mpr ⟨_,hv,rfl⟩)
        rcases d.low_task parks tv low with e|hstop
        · have same := same_key g.unique hv (uOwn (by omega)) e
          have bad : ascent T y i=ascent T y 1 := congrArg (fun e : Wire => e.1.2) same
          rw [bad,(d.center (P:=P) (i:=1) (by decide) d.positive).2.1] at lt
          omega
        · exact stop ⟨v,hv,hstop⟩
      exact ⟨.inl ⟨aq,by change ¬0<level T y q; omega⟩,1,one,
        by change level T y q<1; omega,high⟩
    obtain ⟨M,a,le,own,pres⟩ := g.self_swap free pos m redirect
    exact ⟨M,a,le,.inl own,pres⟩

-- CHECKPOINT rear_release 从真实层表推出仅 Y 经 u 可补后方任务。settle 在 u 已自供后只保留给 u 停车的例外。
#print axioms RearSpan.rear_release
#print axioms RearSpan.settle

include d parks in
theorem RearSpan.normalize (g : Routing T y P A L) (hn : n≤h) :
    ∃ M, Routing T y P A M ∧ travel T M ≤ travel T L ∧
    ∀ i, 0<i → i≤n → Own (ascent T y i)∈M ∨ Loan P M (ascent T y i) := by
  induction n with
  | zero => exact ⟨L,g,Nat.le_refl _,by intros; omega⟩
  | succ n ih =>
    obtain ⟨M,a,le,norm⟩ := ih (by omega)
    have uown : n+1≠1 → Own (ascent T y 1)∈M := by
      intro big
      rcases norm 1 (by decide) (by omega) with own|⟨q,z,m,_⟩
      · exact own
      · have t := (d.center (P:=P) (i:=1) (by decide) d.positive).2.1
        have rel := d.rear_release parks (x:=q) (v:=ascent T y 1) (a.send _ m) (by omega)
        omega
    obtain ⟨N,gN,fee,new,pres⟩ := d.settle parks a (by omega) hn uown
    refine ⟨N,gN,Nat.le_trans fee le,?_⟩
    intro i lo hi
    by_cases eq : i=n+1
    · exact eq.symm ▸ new
    have ne : ascent T y i≠ascent T y (n+1) := by
      intro e
      have p := (d.center (P:=P) lo (Nat.le_trans hi hn)).2.1
      rw [e,(d.center (P:=P) (by omega) hn).2.1] at p
      omega
    rcases norm i lo (by omega) with own|⟨q,z,m,b,p⟩
    · exact .inl (pres _ own (fun e => ne (congrArg Prod.snd e)) ne)
    · have nz := park_off_spine (ascent_spine d.start) (parks.1 _ p).2 (Nat.le_trans hn d.limit)
      exact .inr ⟨q,z,pres _ m (by simp) ne,
        pres _ b (fun e => ne (congrArg Prod.snd e)) nz,p⟩

include parks in
theorem loan_unique {v} (g : Routing T y P A L) (a : Loan P L x) (b : Loan P L v) : x=v := by
  obtain ⟨q,z,_,m,p⟩ := a
  obtain ⟨q',z',_,m',p'⟩ := b
  have nd : (P.map Prod.fst).Nodup := List.pairwise_map.mpr (parks.2.imp fun e => Nat.ne_of_lt e)
  have e := same_key nd p p' rfl
  exact congrArg (fun w : Wire => w.1.2) (same_key g.unique m m' (show z=z' from congrArg Prod.snd e))

-- CHECKPOINT normalize 同时处理整段中心，loan_unique 由停车层唯一性和目标互异推出借用至多一次。
#print axioms RearSpan.normalize
#print axioms loan_unique

end P2775Temporal
