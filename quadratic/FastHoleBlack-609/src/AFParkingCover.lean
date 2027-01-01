import AFHighActual
import AFParkingArrays
namespace AFParkingCover
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFParkGreedy AFParkCoords AFSourceParking AFPhysicalBatch
structure ExactParkSource (rs:List Layer) (p:Bridge.Parking) (r:Bridge.Req) extends ParkSource rs p r where
  seqLen : ∀ a,2≤a→a<p.k→∀ t,realCount globalS p.k a t↔t≤(p.seq a).length
  needReach : r.d≤reach localS p.k (p.k-1) (p.need r.i)
  needMin : ∀ t<p.need r.i,¬r.d≤reach localS p.k (p.k-1) t

theorem realCount_mono {S:Stations} {k a:Int} (hk:3≤k) {u t:Nat}
    (hut:u≤t) (ht:realCount S k a t):realCount S k a u:=by
  induction t generalizing u with
  | zero=>
    have he:u=0:=by omega
    rwa [he]
  | succ t ih=>
    by_cases he:u=t+1
    · rwa [he]
    · exact ih (by omega) (realCount_prev S k a hk t ht)

theorem count_allowed {rs:List Layer} {p:Bridge.Parking} {r:Bridge.Req}
    (src:ExactParkSource rs p r) (a:Int) (ha:2≤a) (hak:a<p.k) {t:Nat}
    (ht:realCount src.localS p.k a t):Bridge.allowed p r a t=true:=by
  have hk:3≤p.k:=by have :=src.kmin;omega
  have hrc:=prefix_real_count src.localS src.globalS src.prefixOf p.k a hk ha t
  have hl: t≤(p.seq a).length:=(src.seqLen a ha hak t).mp (hrc.2 ht)
  unfold Bridge.allowed
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
  refine ⟨hl,?_⟩
  cases t with
  | zero=>exact Or.inl (by omega)
  | succ t=>
    cases t with
    | zero=>exact Or.inl (by omega)
    | succ j=>
      right
      have hgood:g src.globalS p.k a j<src.localS.last:=hrc.1.mp ht
      have hx:=src.sequence a ha j (by omega)
      have heq:(((p.seq a)[j]?).getD 0)<p.last (r.d-1):=by rw [hx,src.lastMatch];exact hgood
      simpa using heq

theorem avail_exact {rs:List Layer} {p:Bridge.Parking} {r:Bridge.Req}
    (src:ExactParkSource rs p r) (a:Int) (ha:2≤a) (hak:a<p.k) {t:Nat}
    (ht:realCount src.localS p.k a t):
    Bridge.avail p r a t=reach src.localS p.k a t-r.d:=by
  have hk:3≤p.k:=by have :=src.kmin;omega
  have hrc:=prefix_real_count src.localS src.globalS src.prefixOf p.k a hk ha t
  have hl: t≤(p.seq a).length:=(src.seqLen a ha hak t).mp (hrc.2 ht)
  have code:Bridge.avail p r a t=codeAvail src.localS src.globalS p.k a r.d t:=by
    cases t with
    | zero=>rfl
    | succ j=>
      have hs:=src.sequence a ha j (by omega)
      simp [Bridge.avail,codeAvail,hs,src.lastMatch]
  exact code.trans (codeAvail_exact src.localS src.globalS src.prefixOf p.k a r.d hk ha t)

theorem need_unique {rs:List Layer} {p:Bridge.Parking} {r:Bridge.Req}
    (src:ExactParkSource rs p r) {q:Nat}
    (hq:r.d≤reach src.localS p.k (p.k-1) q)
    (hmin:∀ j<q,¬r.d≤reach src.localS p.k (p.k-1) j):q=p.need r.i:=by
  by_cases h:q=p.need r.i
  · exact h
  · exfalso
    by_cases hh:q<p.need r.i
    · exact src.needMin q hh hq
    · exact hmin (p.need r.i) (by omega) src.needReach

theorem parking_cover {rs:List Layer} {p:Bridge.Parking} {r:Bridge.Req}
    (src:ExactParkSource rs p r) (a:Int) (ha:2≤a) (hak:a<p.k) {q t:Nat}
    (hq:r.d≤reach src.localS p.k (p.k-1) q)
    (hmin:∀ j<q,¬r.d≤reach src.localS p.k (p.k-1) j)
    (htq:q≤t) (ht4:t≤q+3)
    (ht:realCount src.localS p.k a t) (hreach:r.d≤reach src.localS p.k a t):
    Bridge.Permitted p r a t∧Bridge.avail p r a t=reach src.localS p.k a t-r.d:=by
  have hqe:=need_unique src hq hmin
  have he:=avail_exact src a ha hak ht
  refine ⟨⟨by omega,by omega,by omega,?_⟩,he⟩
  intro u hu hut
  have hk:3≤p.k:=by have :=src.kmin;omega
  exact count_allowed src a ha hak (realCount_mono hk hut ht)

#print axioms realCount_mono
#print axioms count_allowed
#print axioms avail_exact
#print axioms need_unique
#print axioms parking_cover
end AFParkingCover
