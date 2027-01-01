import TeachingLockedCount
namespace TeachingPhysicalRow
open P2775Temporal P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local TeachingMetric TeachingRoute TeachingGlobal TeachingOnlyUnlock TeachingPhysical TeachingSaturationActual
open P2775Temporal.AFBridge P2775Temporal.Scan TeachingPrice TeachingBridge TeachingExactRow TeachingLockedCount

theorem row_reads_lock {T:RootedTree} {y i:Nat} {P:List ParkEntry} {L:List Wire}
    {v:Row} {r:Layer} {p:Pick}
    (g:LegalAF r (asState v) p (greedy r (asState v) p))
    (read:v.l=liveCount T y i P L) (stop:p.stop=1↔i∈layers P)
    (born:p.y=bornCount T y i L):
    (layerAfter v r p).l=liveCount T y (i+1) P L:=by
  classical
  have eq:=congrArg State.l (layer_state_exact v r p g)
  change (layerAfter v r p).l=(p.y:Int)+(if p.stop=1 then 0 else v.l) at eq
  rw [eq,read,born,live_count_recur]
  by_cases h:p.stop=1
  · simp [h,stop.mp h]
  · have hn:¬i∈layers P:=fun e=>h (stop.mpr e)
    simp [h,hn]

-- A prefix of the normal exact row recurrence aligned with the
-- actual selected source wires and actual parking positions.
inductive AlignedPrefix (T:RootedTree) (y:Nat) (P:List ParkEntry) (L:List Wire) :
    Nat→Row→List (Layer×Pick)→Row→Prop where
  | nil {i v}:AlignedPrefix T y P L i v [] v
  | cons {i v r p rs w}:
      r.idx=i→
      LegalAF r (asState v) p (greedy r (asState v) p)→
      (p.stop=1↔i∈layers P)→p.y=bornCount T y i L→
      AlignedPrefix T y P L (i+1) (layerAfter v r p) rs w→
      AlignedPrefix T y P L i v ((r,p)::rs) w

theorem aligned_reads_lock {T:RootedTree} {y i:Nat} {P:List ParkEntry} {L:List Wire}
    {v w:Row} {rs:List (Layer×Pick)}
    (h:AlignedPrefix T y P L i v rs w)
    (read:v.l=liveCount T y i P L):
    w.l=liveCount T y (i+rs.length) P L:=by
  induction h with
  | nil=>simpa using read
  | @cons i v r p rs w idx leg st born tail ih =>
    have e:=row_reads_lock leg read st born
    have q:=ih e
    simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using q

-- At a real parking index, exact row l<=1 and the true alignment
-- actually produce a better original-physics solution (strictly two).
theorem physical_low_row {T:RootedTree} {y r z:Nat} {pre post:List ParkEntry} {A:Holes} {L:List Wire}
    {v:Row} (vy:T.valid y) (ny:y≠T.root) (valid:ValidHoles T.cutTree A) (free:A y=true)
    (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 (inserted pre post r z))
    (g:Routing T y (inserted pre post r z) A L)
    (read:v.l=liveCount T y r (inserted pre post r z) L) (low:v.l≤1):
    ∃ B,SolvesWithin T ⟨y,A⟩ B∧B+2≤routePrice T y (inserted pre post r z) L:=by
  have ll:liveCount T y r (inserted pre post r z) L≤1:=by omega
  obtain ⟨M,hm,le⟩:=live_low_delete vy parks g ll
  exact ⟨_,routing_achieves vy ny valid free (deleted_parks parks) hm,le⟩

theorem live_count_witness {T:RootedTree} {y i:Nat} {P:List ParkEntry} {L:List Wire}
    (h:0<liveCount T y i P L):
    ∃ e∈L,Live T y i P e:=by
  classical
  obtain ⟨e,m,l⟩:=List.countP_pos_iff.mp h
  exact ⟨e,m,of_decide_eq_true l⟩

-- A positive genuine locked count just after an ordinary station
-- leads to full selected source centres over the subsequent corridor.
theorem physical_full_row {T:RootedTree} {y a b:Nat} {P:List ParkEntry} {A:Holes} {L:List Wire}
    {v:Row} (vy:T.valid y) (ny:y≠T.root) (valid:ValidHoles T.cutTree A) (free:A y=true)
    (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 P)
    (g:Routing T y P A L)
    (optimal:∀ B,SolvesWithin T ⟨y,A⟩ B→routePrice T y P L≤B)
    (read:v.l=liveCount T y (a+1) P L) (pos:0<v.l)
    (apos:0<a) (bn:b≤T.dep y)
    (corr:∀ q∈layers P,a<q→b≤q):
    ∀ i,a≤i→i<b→(true,ascent T y i)∈L.map Prod.fst:=by
  obtain ⟨⟨⟨tag,x⟩,w⟩,em,live⟩:=live_count_witness
      (T:=T) (y:=y) (i:=a+1) (P:=P) (L:=L) (by omega)
  have te:tag=true:=live.1
  subst tag
  have early:level T y x≤a:=by have q:=live.2.1;change level T y x<a+1 at q;omega
  have locked:∀ q∈layers P,level T y x<q→b≤q:=by
    intro q qm xq
    by_cases h:a<q
    · exact corr q qm h
    · exact False.elim (live.2.2 ⟨q,qm,xq,by omega⟩)
  exact physical_saturation vy parks g
    (fun _ hm=>optimal _ (routing_achieves vy ny valid free parks hm)) em apos bn early locked

#print axioms row_reads_lock
#print axioms aligned_reads_lock
#print axioms physical_low_row
#print axioms live_count_witness
#print axioms physical_full_row
end TeachingPhysicalRow
