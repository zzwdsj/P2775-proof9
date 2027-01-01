import AFUniversalKeys
namespace AFUniversalAlignment
open P2775Temporal P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open TeachingLockedCount TeachingCutCount TeachingReplayKeys TeachingHistory TeachingChoiceTrace
variable {T:RootedTree} {s:Nat} {Q:List ParkEntry} {P:List Pulse} {Y:List Nat} {A:Holes}
variable {F:List Wire} {u k:List Nat} {b:List Supply}

theorem emitted_bin (sch:Schedule T s Q P Y) (q:Pulse) (m:q∈P):
    (binAt T s (P.flatMap Pulse.emit) q.idx).length=q.emit.length := by
  have nd:(P.map Pulse.idx).Nodup:=List.pairwise_map.mpr (sch.ordered.1.imp (fun h=>by omega))
  have h:=one_row (L:=P) (key:=Pulse.idx) (part:=Pulse.emit) (f:=level T s) nd
    (fun q qm x xm=>sch.ordered.2 q qm x (List.mem_append_right _ xm)) m
  unfold atLevel at h
  unfold binAt
  rw [←List.countP_eq_length_filter]
  exact h

theorem release_source_bin (sch:Schedule T s Q P Y)
    (plan:FrontPlan T s Q A F u k b)
    (rel:∀ x, (true,x)∈F.map Prod.fst↔x∈P.flatMap Pulse.emit) (i:Nat):
    bornCount T s i F=(binAt T s (P.flatMap Pulse.emit) i).length := by
  obtain ⟨M,R,perm⟩:=split_tags F
  rw [born_front_bin perm]
  have nd:((F.map Prod.fst)).Nodup:=(nodup_append_iff.mp plan.distinct).2.1
  have p:((Scan.tagged false M++Scan.tagged true R).map Prod.fst).Nodup:=(perm.map _).nodup_iff.mp nd
  rw [List.map_append,(tag_lists _ _).1,(tag_lists _ _).1] at p
  have nr: (src R).Nodup := List.Pairwise.of_map _ (fun _ _ h=>by intro e;subst_vars;exact h rfl) (nodup_append_iff.mp p).2.1
  have mem (x:Nat):x∈src R↔x∈P.flatMap Pulse.emit:=by
    rw [←rel x,(perm.map Prod.fst).mem_iff,List.map_append,(tag_lists _ _).1,(tag_lists _ _).1]
    simp
  have pp:(src R).Perm (P.flatMap Pulse.emit):=same_points nr sch.unique mem
  unfold binAt
  exact (pp.filter _).length_eq

theorem align_row {es:List Receipt} {rs:List (Layer×Pick)} (sch:Schedule T s Q P Y)
    (read:receiptKeys es=keys rs) (link:es.map receiptKey=P.map pulseKey)
    (plan:FrontPlan T s Q A F u k b)
    (rel:∀ x,(true,x)∈F.map Prod.fst↔x∈P.flatMap Pulse.emit)
    {r:Layer} {p:Pick} (pm:(r,p)∈rs):
    0<r.idx ∧ (p.stop=1↔r.idx∈layers Q) ∧ p.y=bornCount T s r.idx F := by
  have m:TeachingReplayKeys.key r p∈receiptKeys es:=by
    rw [read]
    exact List.mem_map.mpr ⟨(r,p),pm,rfl⟩
  obtain ⟨e,em,eq⟩:=List.mem_map.mp m
  have keyE: e.layer=r ∧ e.pick.stop=p.stop ∧ e.pick.y=p.y:=by simpa [TeachingReplayKeys.key] using eq
  have keyP:receiptKey e∈P.map pulseKey:=by rw [←link];exact List.mem_map.mpr ⟨e,em,rfl⟩
  obtain ⟨q,qm,qe⟩:=List.mem_map.mp keyP
  have keyQ:q.idx=e.layer.idx∧q.stop=e.pick.stop∧q.use.length=e.pick.x∧q.emit.length=e.pick.y:=by simpa [receiptKey,pulseKey] using qe
  have same:q.idx=r.idx:=by rw [keyQ.1,keyE.1]
  have stop:q.stop=p.stop:=keyQ.2.1.trans keyE.2.1
  have emit:q.emit.length=p.y:=keyQ.2.2.2.trans keyE.2.2
  refine ⟨same ▸ sch.pos q qm,?_,?_⟩
  · constructor
    · intro h
      exact (sch.sync r.idx).mpr ⟨q,qm,by omega,same⟩
    · intro h
      obtain ⟨q',q'm,st,sam⟩:=(sch.sync r.idx).mp h
      have nd:(P.map Pulse.idx).Nodup:=List.pairwise_map.mpr (sch.ordered.1.imp (fun h=>by omega))
      have e:q=q':=by
        obtain ⟨i,il,ei⟩:=List.mem_iff_getElem.mp qm
        obtain ⟨j,jl,ej⟩:=List.mem_iff_getElem.mp q'm
        have a:(P.map Pulse.idx)[i]'(by simpa using il)=q.idx:=by simp [ei]
        have b:(P.map Pulse.idx)[j]'(by simpa using jl)=q'.idx:=by simp [ej]
        have ik:i=j:=by
          apply nodup_index_unique (P.map Pulse.idx) nd i j
          · simpa using il
          · simpa using jl
          · have ii:i<(P.map Pulse.idx).length:=by simpa using il
            have jj:j<(P.map Pulse.idx).length:=by simpa using jl
            simp [List.getD,List.getElem?_eq_getElem ii,List.getElem?_eq_getElem jj,a,b,same,sam]
        subst j
        exact ei.symm.trans ej
      rw [←stop,e,st]
  · rw [release_source_bin sch plan rel,←same,emitted_bin sch q qm,emit]

#print axioms emitted_bin
#print axioms release_source_bin
#print axioms align_row
end AFUniversalAlignment

