import TeachingPhysical
import TeachingCorridor
namespace TeachingLockedCount
open P2775Temporal P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local TeachingMetric TeachingRoute TeachingGlobal
open P2775Temporal.AFBridge P2775Temporal.Scan TeachingPrice TeachingBridge

def Live (T:RootedTree) (y i:Nat) (P:List ParkEntry) (e:Wire):Prop:=
  e.1.1=true∧level T y e.1.2<i ∧ ¬∃ q∈layers P,level T y e.1.2<q∧q<i
def Born (T:RootedTree) (y i:Nat) (e:Wire):Prop:=
  e.1.1=true∧level T y e.1.2=i

noncomputable def liveCount (T:RootedTree) (y i:Nat) (P:List ParkEntry) (L:List Wire):Nat:=
  L.countP (fun e=>@decide (Live T y i P e) (Classical.propDecidable _))
noncomputable def bornCount (T:RootedTree) (y i:Nat) (L:List Wire):Nat:=
  L.countP (fun e=>@decide (Born T y i e) (Classical.propDecidable _))

theorem live_recur (T:RootedTree) (y i:Nat) (P:List ParkEntry) (e:Wire):
    Live T y (i+1) P e↔Born T y i e∨(Live T y i P e∧i∉layers P):=by
  unfold Live Born
  constructor
  · rintro ⟨tag,lo,no⟩
    by_cases eq:level T y e.1.2=i
    · exact .inl ⟨tag,eq⟩
    · refine .inr ⟨⟨tag,by omega,?_⟩,?_⟩
      · rintro ⟨q,qm,a,b⟩;exact no ⟨q,qm,a,by omega⟩
      · intro m;exact no ⟨i,m,by omega,by omega⟩
  · rintro (⟨tag,eq⟩|⟨⟨tag,lo,no⟩,not⟩)
    · exact ⟨tag,by omega,by rintro ⟨q,_,a,b⟩;omega⟩
    · refine ⟨tag,by omega,?_⟩
      rintro ⟨q,qm,a,b⟩
      by_cases eq:q=i
      · exact not (eq ▸ qm)
      · exact no ⟨q,qm,a,by omega⟩

theorem born_not_live {T:RootedTree} {y i:Nat} {P:List ParkEntry} {e:Wire}
    (b:Born T y i e):¬Live T y i P e:=by
  rintro ⟨_,lo,_⟩
  have eq:=b.2;omega

theorem live_count_recur (T:RootedTree) (y i:Nat) (P:List ParkEntry) (L:List Wire):
    liveCount T y (i+1) P L=bornCount T y i L+
      (if i∈layers P then 0 else liveCount T y i P L):=by
  classical
  induction L with
  | nil=>simp [liveCount,bornCount]
  | cons e L ih=>
    have h:=live_recur T y i P e
    by_cases b:Born T y i e
    · have n:=born_not_live (P:=P) b
      have q:=h.mpr (.inl b)
      simp only [liveCount,bornCount,List.countP_cons,decide_eq_true_eq,b,n,q,if_true,if_false] at *
      by_cases p:i∈layers P <;> simp [p] at * <;> omega
    · by_cases p:i∈layers P
      · have n:¬Live T y (i+1) P e:=by rw [h];simp [b,p]
        simp [liveCount,bornCount,List.countP_cons,b,n,p] at ih ⊢;omega
      · have q:Live T y (i+1) P e↔Live T y i P e:=by rw [h];simp [b,p]
        by_cases w:Live T y i P e
        · have e1:=q.mpr w
          simp [liveCount,bornCount,List.countP_cons,p,b,w,e1] at ih ⊢;omega
        · have e1:¬Live T y (i+1) P e:=by rwa [q]
          simp [liveCount,bornCount,List.countP_cons,p,b,w,e1] at ih ⊢;omega

theorem live_target_future {T:RootedTree} {y i:Nat} {P:List ParkEntry} {A:Holes} {L:List Wire}
    (g:Routing T y P A L) {e:Wire} (m:e∈L) (l:Live T y i P e):
    i<level T y e.2:=by
  have can:=g.send e m
  unfold CanSend at can
  rw [l.1] at can
  simp only [if_true] at can
  obtain ⟨_,q,qm,lo,hi⟩:=can
  by_cases h:q<i
  · exact False.elim (l.2.2 ⟨q,qm,lo,h⟩)
  · omega

theorem ordered_before {T:RootedTree} {y r z:Nat} {pre post:List ParkEntry}
    (p:ValidParks T.cutTree (ascent T y) (T.dep y) 0 (inserted pre post r z)):
    (∀ q∈layers pre,q<r) ∧ (∀ q∈layers post,r<q):=by
  have pp:=p.2
  unfold inserted at pp
  rw [List.pairwise_append] at pp
  constructor
  · intro q m
    obtain ⟨e,em,eq⟩:=List.mem_map.mp m
    rw [←eq]
    exact pp.2.2 e em (r,z) (by simp)
  · intro q m
    obtain ⟨e,em,eq⟩:=List.mem_map.mp m
    rw [←eq]
    exact (List.pairwise_cons.mp pp.2.1).1 e em

theorem live_lockedAt {T:RootedTree} {y r z:Nat} {pre post:List ParkEntry} {A:Holes} {L:List Wire}
    (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 (inserted pre post r z))
    (g:Routing T y (inserted pre post r z) A L) {e:Wire} (m:e∈L):
    Live T y r (inserted pre post r z) e↔LockedAt T y r pre e:=by
  have ⟨a,b⟩:=ordered_before parks
  constructor
  · intro l
    refine ⟨l.1,l.2.1,live_target_future g m l,?_⟩
    rintro ⟨q,qm,lo,hi⟩
    apply l.2.2
    exact ⟨q,by unfold inserted layers at *; simp only [List.map_append,List.map_cons,List.mem_append,List.mem_cons];exact .inl qm,lo,hi⟩
  · rintro ⟨tag,lo,hi,no⟩
    refine ⟨tag,lo,?_⟩
    rintro ⟨q,qm,xq,qr⟩
    have m':q∈layers pre∨q=r∨q∈layers post:=by simpa [inserted,layers,List.mem_append] using qm
    rcases m' with h|rfl|h
    · exact no ⟨q,h,xq,qr⟩
    · omega
    · have h':=b q h
      omega

theorem count_one_unique {α:Type} (L:List α) (p:α→Prop)
    (h:L.countP (fun e=>@decide (p e) (Classical.propDecidable _))≤1):
    ∀ e∈L,∀ f∈L,p e→p f→e=f:=by
  classical
  induction L with
  | nil=>simp
  | cons x xs ih=>
    simp only [List.countP_cons,decide_eq_true_eq] at h
    by_cases px:p x
    · simp [px] at h
      have no:∀ e∈xs,¬p e:=h
      intro e em f fm pe pf
      rcases List.mem_cons.mp em with he|he
      · rcases List.mem_cons.mp fm with hf|hf
        · exact he.trans hf.symm
        · exact False.elim (no f hf pf)
      · exact False.elim (no e he pe)
    · simp [px] at h
      intro e em f fm pe pf
      rcases List.mem_cons.mp em with rfl|em
      · exact False.elim (px pe)
      rcases List.mem_cons.mp fm with rfl|fm
      · exact False.elim (px pf)
      exact ih h e em f fm pe pf

theorem live_low_delete {T:RootedTree} {y r z:Nat} {pre post:List ParkEntry} {A:Holes} {L:List Wire}
    (vy:T.valid y) (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 (inserted pre post r z))
    (g:Routing T y (inserted pre post r z) A L)
    (low:liveCount T y r (inserted pre post r z) L≤1):
    ∃ M, Routing T y (removed pre post) A M∧
      TeachingOnlyUnlock.routePrice T y (removed pre post) M+2≤
      TeachingOnlyUnlock.routePrice T y (inserted pre post r z) L:=by
  apply low_lock_delete vy parks g
  intro e em f fm le lf
  exact count_one_unique L _ low e em f fm ((live_lockedAt parks g em).mpr le)
      ((live_lockedAt parks g fm).mpr lf)

#print axioms live_recur
#print axioms live_count_recur
#print axioms live_target_future
#print axioms live_lockedAt
#print axioms count_one_unique
#print axioms live_low_delete
end TeachingLockedCount
