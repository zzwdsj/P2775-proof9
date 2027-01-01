import AFHighDispatch
namespace AFShortAdvance
open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)
open AFPrice AFPricePhysical AFMain AFProgress AFZeroSmall AFHighSource AFHighClass AFHighDispatch

-- Short ending zero at or after the next cut. This is an actual prefix
-- split, not a promise that a newly computed state will need zero later.
theorem short_after_unit {e:State} {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer} {n:Int}
    (hr:∀ u∈cur::rest,u.real)
    {qs tail:List Layer} -- only layer equality is needed here
    {raw:List Raw} {w:State} {z k:Int}
    (h:RawTrace e raw w z) (hz:w.b=0)
    (he:raw.map Raw.r=cur.rows++qs)
    (hpost:Run w tail k)
    (hrows:qs++tail=layerRows rest++[terminal])
    (hwindow:∃ rr,layerRows ((cur::rest).take 6)=raw.map Raw.r++rr)
    (hcost:z+k=n):
    ∃ p u a b,p.map Raw.r=cur.rows∧RawTrace e p u a∧
      Run u (layerRows rest++[terminal]) b∧a+b=n∧
      (u.b=0∨∃ nxt more,rest=nxt::more∧UnitShort u nxt more terminal b):=by
  obtain ⟨p,q,hs,hp,hq⟩:=map_raw_split he
  rw [hs] at h
  obtain ⟨u,a,c,hu,hv,hd⟩:=AFSelection.Actual.raw_split h
  have htail:=AFShort.rawTrace_append_run hv hpost
  rw [hq,hrows] at htail
  refine ⟨p,u,a,c+k,hp,hu,htail,by omega,?_⟩
  cases q with
  | nil=>
    cases hv
    exact .inl hz
  | cons q qs'=>
    right
    cases rest with
    | nil=>
      have he':raw.map Raw.r=cur.rows++(q::qs').map Raw.r:=by rw [he,hq]
      obtain ⟨rr,hh,_⟩:=window_shift_prefix cur [] hr he' hwindow
      simp [layerRows] at hh
    | cons nxt more=>
      refine ⟨nxt,more,rfl,?_⟩
      have he':raw.map Raw.r=cur.rows++(q::qs').map Raw.r:=by rw [he,hq]
      obtain ⟨rr,hh,hsix⟩:=window_shift_prefix cur (nxt::more) hr he' hwindow
      have hqrows:(q::qs').map Raw.r++tail=nxt.rows++layerRows more++[terminal]:=by
        rw [hq,hrows]
        rfl
      exact ⟨q::qs',tail,w,c,k,hqrows,hv,hz,hsix,⟨rr,hh⟩,hpost,by omega⟩

#print axioms short_after_unit
end AFShortAdvance
