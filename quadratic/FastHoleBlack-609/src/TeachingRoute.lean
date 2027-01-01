import TeachingMetric
namespace TeachingRoute
open P2775Temporal P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open TeachingMetric

def inserted (pre post:List ParkEntry) (r z:Nat):List ParkEntry:=pre++(r,z)::post
def removed (pre post:List ParkEntry):List ParkEntry:=pre++post

theorem delete_sublist (pre post:List ParkEntry) (r z:Nat):
  (removed pre post).Sublist (inserted pre post r z):=by
  unfold removed inserted
  exact (List.Sublist.cons _ (List.Sublist.refl _)).append_left pre

theorem deleted_parks {T:CutTree} {path:Nat→Nat} {n:Nat} {pre post:List ParkEntry} {r z:Nat}
    (p:ValidParks T path n 0 (inserted pre post r z)):
    ValidParks T path n 0 (removed pre post):=
  ⟨fun e em=>p.1 e ((delete_sublist pre post r z).subset em),
    p.2.sublist (delete_sublist pre post r z)⟩

theorem layers_delete (pre post:List ParkEntry) (r z q:Nat):
    q∈layers (inserted pre post r z) ↔ q=r∨q∈layers (removed pre post):=by
  simp [layers,inserted,removed,List.mem_append,or_assoc,or_left_comm]

theorem tasks_delete {T:RootedTree} {y r z v:Nat} {pre post:List ParkEntry} :
    Tasks T y (inserted pre post r z) v↔v=z∨Tasks T y (removed pre post) v:=by
  unfold Tasks taskVertices
  simp [inserted,removed,List.mem_append,or_assoc,or_left_comm]

theorem removed_task_absent {T:RootedTree} {y r z:Nat} {pre post:List ParkEntry}
    (vy:T.valid y) (p:ValidParks T.cutTree (ascent T y) (T.dep y) 0 (inserted pre post r z)):
    ¬Tasks T y (removed pre post) z:=by
  have nd:=taskVertices_nodup (ascent_spine vy) p
  change (mainRange (ascent T y) 0 (T.dep y)++(inserted pre post r z).map Prod.snd).Nodup at nd
  simp only [inserted,List.map_append,List.map_cons] at nd
  have perm:(mainRange (ascent T y) 0 (T.dep y)++pre.map Prod.snd++z::post.map Prod.snd).Perm
      (z::(mainRange (ascent T y) 0 (T.dep y)++pre.map Prod.snd++post.map Prod.snd)):=List.perm_middle
  have nn:=perm.nodup_iff.mp (by simpa [List.append_assoc] using nd)
  have no: z∉mainRange (ascent T y) 0 (T.dep y)++pre.map Prod.snd++post.map Prod.snd:=(List.nodup_cons.mp nn).1
  simpa [Tasks,taskVertices,removed,List.append_assoc] using no

theorem task_iff_without {T:RootedTree} {y r z v:Nat} {pre post:List ParkEntry}
    (vy:T.valid y) (p:ValidParks T.cutTree (ascent T y) (T.dep y) 0 (inserted pre post r z)):
    Tasks T y (removed pre post) v↔Tasks T y (inserted pre post r z) v ∧ v≠z:=by
  have abs:=removed_task_absent vy p
  rw [tasks_delete]
  constructor
  · intro h
    exact ⟨.inr h,fun eq=>abs (eq ▸ h)⟩
  · rintro ⟨h,ne⟩
    exact h.resolve_left ne

theorem payment_later {T:RootedTree} {y r z w:Nat} {pre post:List ParkEntry} {A:Holes} {a:Supply}
    (lz:level T y z=r) (later:r<level T y w)
    (pay:CanSend T y (inserted pre post r z) A a z):
    CanSend T y (removed pre post) A a w:=by
  rcases a with ⟨tag,x⟩
  cases tag
  · exact pay
  · change ((A x=true∧¬0<level T y x)∨Tasks T y (inserted pre post r z) x)∧
        ∃ q∈layers (inserted pre post r z),level T y x<q∧q<level T y z at pay
    obtain ⟨src,q,qm,xq,qz⟩:=pay
    have ne:x≠z:=by intro e;subst x;omega
    have sm:((A x=true∧¬0<level T y x)∨Tasks T y (removed pre post) x):=by
      rcases src with h|h
      · exact .inl h
      · exact .inr ((tasks_delete (pre:=pre) (post:=post) (r:=r) (z:=z)).mp h |>.resolve_left ne)
    exact ⟨sm,q,((layers_delete pre post r z q).mp qm).resolve_left (by omega),xq,by omega⟩

theorem old_source_reuses_after {T:RootedTree} {y r z x w u:Nat} {pre post:List ParkEntry} {A:Holes}
    (lz:level T y z=r) (earlier:level T y x<r)
    (src:CanSend T y (inserted pre post r z) A (true,x) w)
    (new:CanSend T y (inserted pre post r z) A (true,z) u):
    CanSend T y (removed pre post) A (true,x) u:=by
  have ne:x≠z:=by intro e;subst x;omega
  obtain ⟨s0,_,_,_,_⟩:=src
  obtain ⟨_,q,qm,zq,qu⟩:=new
  change level T y z<q at zq
  rw [lz] at zq
  have sm:((A x=true∧¬0<level T y x)∨Tasks T y (removed pre post) x):=by
    rcases s0 with h|h
    · exact .inl h
    · exact .inr ((tasks_delete (pre:=pre) (post:=post) (r:=r) (z:=z)).mp h |>.resolve_left ne)
  exact ⟨sm,q,((layers_delete pre post r z q).mp qm).resolve_left (by omega),show level T y x<q from by omega,qu⟩

-- Old delayed release selected, born earlier than r, not previously
-- unlocked before r. This includes all wires genuinely dependent on r.
def LockedAt (T:RootedTree) (y r:Nat) (pre:List ParkEntry) (e:Wire):Prop:=
  e.1.1=true ∧ level T y e.1.2<r ∧ r<level T y e.2 ∧
    ¬∃ q∈layers pre,level T y e.1.2<q∧q<r

theorem rest_wire_survives {T:RootedTree} {y r z:Nat} {pre post:List ParkEntry} {A:Holes} {e:Wire}
    (source:e.1≠(true,z)) (old:CanSend T y (inserted pre post r z) A e.1 e.2)
    (notLocked:¬LockedAt T y r pre e):
    CanSend T y (removed pre post) A e.1 e.2:=by
  rcases e with ⟨⟨tag,x⟩,u⟩
  cases tag
  · exact old
  · have ne:x≠z:=by intro eq;subst x;exact source rfl
    obtain ⟨su,q,qm,xq,qu⟩:=old
    have sm:((A x=true∧¬0<level T y x)∨Tasks T y (removed pre post) x):=by
      rcases su with h|h
      · exact .inl h
      · exact .inr ((tasks_delete (pre:=pre) (post:=post) (r:=r) (z:=z)).mp h |>.resolve_left ne)
    rcases (layers_delete pre post r z q).mp qm with eq|ok
    · subst q
      by_cases ex:∃ q∈layers pre,level T y x<q∧q<r
      · obtain ⟨p,pm,xp,pr⟩:=ex
        refine ⟨sm,p,?_,xp,by omega⟩
        simp [layers,removed,List.mem_append] at pm ⊢
        exact .inl pm
      · exact False.elim (notLocked ⟨rfl,xq,qu,ex⟩)
    · exact ⟨sm,q,ok,xq,qu⟩

-- Generic prefix replacement on the actual one-use tagged routing model.
-- Changed sources are a subset of the old prefix; changed targets are
-- exactly the old prefix except the deleted park task z.
theorem replace_prefix {T:RootedTree} {y r z:Nat} {pre post:List ParkEntry} {A:Holes}
    (vy:T.valid y) (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 (inserted pre post r z))
    {old new rest:List Wire}
    (route:Routing T y (inserted pre post r z) A (old++rest))
    (zold:z∈old.map Prod.snd)
    (srcND:(new.map Prod.fst).Nodup)
    (srcSub:∀ x∈new.map Prod.fst,x∈old.map Prod.fst)
    (dstND:(new.map Prod.snd).Nodup)
    (dst_eq:∀ v,v∈new.map Prod.snd↔v∈old.map Prod.snd∧v≠z)
    (nSend:∀ e∈new,CanSend T y (removed pre post) A e.1 e.2)
    (rSend:∀ e∈rest,CanSend T y (removed pre post) A e.1 e.2):
    Routing T y (removed pre post) A (new++rest):=by
  have sr:=route.sources
  have de:=route.unique
  rw [List.map_append] at sr de
  obtain ⟨_,restSrc,srcDis⟩:=nodup_append_iff.mp sr
  obtain ⟨_,restDst,dstDis⟩:=nodup_append_iff.mp de
  have abs:z∉rest.map Prod.snd:=fun h=>dstDis z zold z h rfl
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.map_append]
    exact nodup_append_iff.mpr ⟨srcND,restSrc,fun x xm y ym=>srcDis x (srcSub x xm) y ym⟩
  · rw [List.map_append]
    exact nodup_append_iff.mpr ⟨dstND,restDst,fun x xm y ym=>dstDis x ((dst_eq x).mp xm).1 y ym⟩
  · intro v
    rw [List.map_append,List.mem_append,dst_eq,task_iff_without vy parks,←route.cover,List.map_append,List.mem_append]
    constructor
    · rintro (h|h)
      · exact ⟨.inl h.1,h.2⟩
      · exact ⟨.inr h,fun e=>abs (e ▸ h)⟩
    · rintro ⟨h,ne⟩
      rcases h with h|h
      · exact .inl ⟨h,ne⟩
      · exact .inr h
  · intro e em
    rcases List.mem_append.mp em with h|h
    · exact nSend e h
    · exact rSend e h

#print axioms deleted_parks
#print axioms removed_task_absent
#print axioms task_iff_without
#print axioms payment_later
#print axioms old_source_reuses_after
#print axioms rest_wire_survives
#print axioms replace_prefix
end TeachingRoute
