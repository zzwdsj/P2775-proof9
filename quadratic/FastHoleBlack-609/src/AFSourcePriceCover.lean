import AFSourceRequestCover
namespace AFSourcePriceCover
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (LayerUnit layerRows)
open AFPrice AFPricePhysical AFVirtualPhysical AFVirtualHandoff AFSelection.Actual
open AFPhysicalBatch AFParking AFParkGreedy AFHighActual

theorem priceList_nonneg (p:Int) (rs:List Layer) (hp:0≤p):
    ∀ z∈priceList p rs,0≤z:=by
  induction rs generalizing p with
  | nil=>simp [priceList]
  | cons r rs ih=>
    intro z hz
    have hm: z∈sidePrices p r++priceList (p+1) rs:=(AFProject.sortedMerge_perm _ _).mem_iff.mp hz
    rcases List.mem_append.mp hm with h|h
    · obtain ⟨d,_,rfl⟩:=List.mem_map.mp h
      omega
    · exact ih (p+1) (by omega) _ h

theorem fullPrice_nonneg (p:Int) (rs:List Layer) (hp:0≤p):
    ∀ z∈fullPriceList p rs,0≤z:=by
  induction rs generalizing p with
  | nil=>simp [fullPriceList,supplyStream]
  | cons r rs ih=>
    intro z hz
    rw [full_prices_cons] at hz
    rcases List.mem_append.mp hz with h|h
    · rcases List.mem_append.mp h with h|h
      · cases e:r.realHole <;> simp [e] at h
        omega
      · obtain ⟨d,_,rfl⟩:=List.mem_map.mp h
        omega
    · exact ih (p+1) (by omega) _ h

theorem source_price_bounds {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (ticket:P2775Temporal.AFBridge.Ticket)
    (ok:Rows.SliceOK (layoutSlice L ticket)) (i:Nat) (hi:i≤(layoutSlice L ticket).R):
    let us:=L.units.drop ticket.2.2.1
    let R0:=ticket.2.2.2-ticket.2.2.1
    let G:=priceList 0 (rowPrefix us i)
    let W:=rowWindowPrices us R0 i
    (∀ z∈G,0≤z∧z≤2000)∧(∀ z∈W,0≤z∧z≤2000)∧G.length≤1000∧W.length≤1000:=by
  let us:=L.units.drop ticket.2.2.1
  let R0:=ticket.2.2.2-ticket.2.2.1
  let sl:=layoutSlice L ticket
  let block:=Rows.make sl
  have ncap:i≤us.length:=by
    change i≤sl.R at hi
    have ht:=ok.finish
    change sl.R≤sl.N at ht
    change i≤sl.N
    omega
  have good:Rows.Good (Rows.row block i 1 false):=Rows.row_ok (Rows.local_of_slice ok) hi (by omega) (by simp)
  have hm:=layout_row_match vs va L eq ticket i 1 false ncap good
  have sorted:∀ r∈rowPrefix us i,r.side.Pairwise (·≤·):=by
    apply AFHighDispatch.source_sorted_rows vs va
    intro r hr
    rw [←eq,AFSourceLayout.rows_eq]
    apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    right
    unfold rowPrefix layerRows at hr
    unfold layerRows
    obtain ⟨l,hl,hr⟩:=List.mem_flatten.mp hr
    obtain ⟨u,hu,he⟩:=List.mem_map.mp hl
    exact List.mem_flatten.mpr ⟨l,List.mem_map.mpr ⟨u,List.mem_of_mem_drop (List.mem_of_mem_take hu),he⟩,hr⟩
  have real:∀ u∈us,u.real:=fun u hu=>L.unitsReal u (List.mem_of_mem_drop hu)
  have gp:(Rows.past block.f i)=priceList 0 (rowPrefix us i):=
    source_prefix_side_equal us L.terminal R0 i ncap real sorted good.old.sorted
  have wp:(Rows.win block i)=rowWindowPrices us R0 i:=
    source_window_equal us L.terminal R0 i ncap real good.new.sorted
  have o:Rows.origin block=0:=source_slice_origin us L.terminal R0
  dsimp only
  refine ⟨?_,?_,?_ ,?_⟩
  · intro z hz
    have hm':z∈Rows.past block.f i:=by rwa [gp]
    obtain ⟨j,hj,he⟩:=List.mem_iff_getElem.mp hm'
    have hb:=good.old.range j hj
    change -2000≤Rows.item (Rows.past block.f i) j-Rows.origin block ∧ Rows.item (Rows.past block.f i) j-Rows.origin block≤2000 at hb
    rw [o] at hb
    have hj':Rows.item (Rows.past block.f i) j=z:=by simp [Rows.item,List.getElem?_eq_getElem hj,he]
    rw [hj'] at hb
    exact ⟨priceList_nonneg 0 _ (by omega) z hz,by omega⟩
  · intro z hz
    have hn:z∈AFSelection.sortInt (fullPriceList (rowPrefix us i).length (rowWindow us R0 i)):=hz
    have hpure:0≤z:=fullPrice_nonneg _ _ (by omega) z ((AFSelection.sortInt_perm _).mem_iff.mp hn)
    have hm':z∈Rows.win block i:=by rwa [wp]
    obtain ⟨j,hj,he⟩:=List.mem_iff_getElem.mp hm'
    have hb:=good.new.range j hj
    change -2000≤Rows.item (Rows.win block i) j-Rows.origin block ∧ Rows.item (Rows.win block i) j-Rows.origin block≤2000 at hb
    rw [o] at hb
    have hj':Rows.item (Rows.win block i) j=z:=by simp [Rows.item,List.getElem?_eq_getElem hj,he]
    rw [hj'] at hb
    exact ⟨hpure,by omega⟩
  · change (priceList 0 (rowPrefix us i)).length≤1000
    rw [←gp];exact good.old.size
  · change (rowWindowPrices us R0 i).length≤1000
    rw [←wp];exact good.new.size

theorem pref_bounded (L:List Int) (h:∀ z∈L,0≤z∧z≤2000) (n:Nat):
    AFProject.pref L n≤2000*(L.length:Int):=by
  induction L generalizing n with
  | nil=>simp [AFProject.pref]
  | cons x xs ih=>
    cases n with
    | zero=>simp [AFProject.pref];omega
    | succ n=>
      have hx:=h x (by simp)
      have hs:=ih (fun z hz=>h z (by simp [hz])) n
      change x+AFProject.pref xs n≤2000*((x::xs).length:Int)
      simp only [List.length_cons,Int.natCast_succ]
      omega

theorem safe_penalty {e:Entry} (hc:Bridge.Word e.cost)
    {rs:List Layer} {u:Int} {W:List Int} {v:Nat}
    (hG:∀ z∈priceList 0 rs,0≤z∧z≤2000) (hg:(priceList 0 rs).length≤1000)
    (hW:∀ z∈W,0≤z∧z≤2000) (hw:W.length≤1000):
    rowBase e rs u<R∧rowBase e rs u+AFProject.pref W v<R:=by
  have h1:=pref_bounded (priceList 0 rs) hG (mass e rs u).toNat
  have h2:=pref_bounded W hW v
  unfold rowBase Bridge.Word at *
  change e.cost+AFProject.pref (priceList 0 rs) (mass e rs u).toNat<1099511627776∧
    e.cost+AFProject.pref (priceList 0 rs) (mass e rs u).toNat+AFProject.pref W v<1099511627776
  omega
#print axioms priceList_nonneg
#print axioms fullPrice_nonneg
#print axioms source_price_bounds
#print axioms pref_bounded
#print axioms safe_penalty
end AFSourcePriceCover
