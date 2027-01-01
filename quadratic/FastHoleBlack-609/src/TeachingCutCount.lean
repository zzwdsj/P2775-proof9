import TeachingPlanKeys
namespace TeachingCutCount
open P2775Temporal P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open P2775Temporal.AFBridge P2775Temporal.Scan TeachingLockedCount TeachingPlanKeys

theorem live_append (T:RootedTree) (y i:Nat) (P:List ParkEntry) (L M:List Wire):
    liveCount T y i P (L++M)=liveCount T y i P L+liveCount T y i P M:=by
  exact List.countP_append

theorem born_append (T:RootedTree) (y i:Nat) (L M:List Wire):
    bornCount T y i (L++M)=bornCount T y i L+bornCount T y i M:=by
  exact List.countP_append

theorem live_zero {T:RootedTree} {y i:Nat} {P:List ParkEntry} {L:List Wire}
    (h:∀ e∈L,¬Live T y i P e):liveCount T y i P L=0:=by
  classical
  unfold liveCount
  rw [List.countP_eq_length_filter,List.filter_eq_nil_iff.mpr]
  · rfl
  · intro e em
    simpa using h e em

theorem live_all {T:RootedTree} {y i:Nat} {P:List ParkEntry} {L:List Wire}
    (h:∀ e∈L,Live T y i P e):liveCount T y i P L=L.length:=by
  classical
  unfold liveCount
  rw [List.countP_eq_length_filter,List.filter_eq_self.mpr]
  intro e em
  simpa using h e em

theorem born_zero {T:RootedTree} {y i:Nat} {L:List Wire}
    (h:∀ e∈L,¬Born T y i e):bornCount T y i L=0:=by
  classical
  unfold bornCount
  rw [List.countP_eq_length_filter,List.filter_eq_nil_iff.mpr]
  · rfl
  · intro e em
    simpa using h e em

theorem stop_cut {T:RootedTree} {y s h i:Nat} {P Q:List ParkEntry}
    (d:Divide T y s h P Q) (ip:0<i):
    h+i∈layers (joinStops h P Q)↔i∈layers Q:=by
  rw [layer_join]
  constructor
  · rintro (m|⟨j,jm,eq⟩)
    · have l:=d.layer m;omega
    · have e:i=j:=by omega
      exact e.symm ▸ jm
  · intro m
    exact .inr ⟨i,m,rfl⟩

theorem birth_cut_exact {T:RootedTree} {y s h i:Nat} {P Q:List ParkEntry}
    {A B:Holes} {R U K I F:List Wire}
    (d:Divide T y s h P Q) (g:Both T y s h P Q A B R U K I F)
    (ip:0<i):
    bornCount T y (h+i) (laid R U K I F)=bornCount T s i F:=by
  classical
  have blk:=d.blocks g
  have zr:bornCount T y (h+i) R=0:=born_zero (fun e m h' =>by
    have z:=(blk.inner e m).1;have z':=(h'.2);omega)
  have zu:bornCount T y (h+i) U=0:=born_zero (fun e m h' =>by
    have z:=(blk.openOut e m).1;have z':=(h'.2);omega)
  have zk:bornCount T y (h+i) K=0:=born_zero (fun e m h' =>by
    have z:=(blk.waitOut e m).1;have z':=(h'.2);omega)
  have zi:bornCount T y (h+i) I=0:=born_zero (fun e m h' =>by
    have v:=g.2.borrow e.1 (List.mem_map.mpr ⟨e,m,rfl⟩)
    have x:=v.1
    have t:=h'.1
    rw [x] at t
    cases t)
  have ef:bornCount T y (h+i) F=bornCount T s i F:=by
    unfold bornCount
    congr 1
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    unfold Born
    rw [d.proj]
    constructor <;> rintro ⟨tag,he⟩ <;> exact ⟨tag,by omega⟩
  simp only [laid,born_append,zr,zu,zk,zi,ef,Nat.zero_add]

theorem locked_cut_exact {T:RootedTree} {y s h:Nat} {P Q:List ParkEntry}
    {A B:Holes} {R U K I F:List Wire}
    (d:Divide T y s h P Q) (g:Both T y s h P Q A B R U K I F)
    (agree:∀ x,0<level T s x→A x=B x):
    liveCount T y (h+1) (joinStops h P Q) (laid R U K I F)=K.length:=by
  classical
  have blk:=d.blocks g
  have route:=d.rebuild g agree
  have rm:∀ e∈R,e∈laid R U K I F:=by intro e m;apply List.mem_append_left;apply List.mem_append_left;exact m
  have im:∀ e∈I,e∈laid R U K I F:=by intro e m;apply List.mem_append_right;apply List.mem_append_left;exact m
  have zr:liveCount T y (h+1) (joinStops h P Q) R=0:=live_zero (fun e m le=>by
    have f:=live_target_future route (rm e m) le
    have b:=(blk.inner e m).2;omega)
  have zi:liveCount T y (h+1) (joinStops h P Q) I=0:=live_zero (fun e m le=>by
    have f:=live_target_future route (im e m) le
    have b:=(blk.backIn e m).2;omega)
  have zf:liveCount T y (h+1) (joinStops h P Q) F=0:=live_zero (fun e m le=>by
    have b:=(blk.later e m).1
    have c:=le.2.1;omega)
  have zu:liveCount T y (h+1) (joinStops h P Q) U=0:=live_zero (fun e m le=>by
    have v:Unlocked T y P e.1:=(blk.openOut e m).2.2
    rcases v with q|⟨r,rm,b⟩
    · have t:=le.1
      rw [q] at t
      cases t
    · have c:=d.layer rm
      exact le.2.2 ⟨r,layer_join.mpr (.inl rm),b,by omega⟩)
  have kk:liveCount T y (h+1) (joinStops h P Q) K=K.length:=live_all (fun e m=>by
    have v:=blk.waitOut e m
    have lock:¬Unlocked T y P e.1:=v.2.2
    have tag:e.1.1=true:=by
      cases x:e.1.1
      · exact False.elim (lock (.inl x))
      · rfl
    refine ⟨tag,by have a:=v.1;omega,?_⟩
    rintro ⟨q,qm,lo,hi⟩
    rcases layer_join.mp qm with pm|⟨j,jm,eq⟩
    · exact lock (.inr ⟨q,pm,lo⟩)
    · have jp:=d.positive jm
      omega)
  simp only [laid,live_append,zr,zu,zi,zf,kk,Nat.zero_add,Nat.add_zero]

theorem born_true_tagged (T:RootedTree) (s i:Nat) (R:PairList Nat):
    bornCount T s i (Scan.tagged true R)=(binAt T s (src R) i).length:=by
  classical
  unfold bornCount Scan.tagged binAt src
  rw [List.countP_map,List.countP_eq_length_filter]
  rw [List.filter_map,List.length_map]
  apply congrArg List.length
  apply congrArg (fun f=>List.filter f R)
  funext e
  apply Bool.eq_iff_iff.mpr
  simp [Born,Function.comp_def]

theorem born_false_tagged (T:RootedTree) (s i:Nat) (R:PairList Nat):
    bornCount T s i (Scan.tagged false R)=0:=by
  apply born_zero
  intro e m
  obtain ⟨x,_,rfl⟩:=List.mem_map.mp m
  simp [Born]

theorem born_front_bin {T:RootedTree} {s i:Nat} {F:List Wire} {raw R:PairList Nat}
    (pm:F.Perm (Scan.tagged false raw++Scan.tagged true R)):
    bornCount T s i F=(binAt T s (src R) i).length:=by
  classical
  have e:bornCount T s i F=bornCount T s i (Scan.tagged false raw++Scan.tagged true R):=
    pm.countP_eq _
  rw [e,born_append,born_false_tagged,born_true_tagged,Nat.zero_add]

#print axioms stop_cut
#print axioms birth_cut_exact
#print axioms locked_cut_exact
#print axioms born_front_bin
end TeachingCutCount
