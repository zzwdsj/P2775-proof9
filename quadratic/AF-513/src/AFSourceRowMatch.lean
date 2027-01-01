import AFRowRank
namespace P2775Temporal.AFBridge
open Scan
open AFZeroSmall (LayerUnit layerRows)
open AFPrice

def centerPrices (p:Int) : List Layer→List Int
  | []=>[]
  | r::rs=>(if r.realHole then [p] else [])++centerPrices (p+1) rs

def sideStream (p:Int) : List Layer→List Int
  | []=>[]
  | r::rs=>sidePrices p r++sideStream (p+1) rs

theorem center_prices_count (p:Int) (rs:List Layer) :
    ((centerPrices p rs).length:Int)=centerCount rs := by
  induction rs generalizing p with
  | nil=>rfl
  | cons r rs ih=>
    cases h:r.realHole <;> simp [centerPrices,centerCount,h,ih] <;> omega

theorem center_prices_sum (p:Int) (rs:List Layer) :
    (centerPrices p rs).sum=centerFee p rs := by
  induction rs generalizing p with
  | nil=>rfl
  | cons r rs ih=>
    cases h:r.realHole <;> simp [centerPrices,centerFee,h,ih]

theorem center_prices_append (p:Int) (rs ts:List Layer) :
    centerPrices p (rs++ts)=centerPrices p rs++centerPrices (p+rs.length) ts := by
  induction rs generalizing p with
  | nil=>simp [centerPrices]
  | cons r rs ih=>
    simp only [List.cons_append,centerPrices,ih,List.length_cons,Int.natCast_add,List.append_assoc]
    rw [show p+1+(rs.length:Int)=p+((rs.length:Int)+1) by omega]
    rfl

theorem side_stream_append (p:Int) (rs ts:List Layer) :
    sideStream p (rs++ts)=sideStream p rs++sideStream (p+rs.length) ts := by
  induction rs generalizing p with
  | nil=>simp [sideStream]
  | cons r rs ih=>
    simp only [List.cons_append,sideStream,ih,List.length_cons,Int.natCast_add,List.append_assoc]
    rw [show p+1+(rs.length:Int)=p+((rs.length:Int)+1) by omega]
    rfl

theorem price_list_perm_stream (p:Int) (rs:List Layer) :
    (priceList p rs).Perm (sideStream p rs) := by
  induction rs generalizing p with
  | nil=>rfl
  | cons r rs ih=>
    exact (AFProject.sortedMerge_perm _ _).trans ((List.Perm.refl _).append (ih (p+1)))

theorem no_side_stream (p:Int) (rs:List Layer) (h:∀ r∈rs,r.side=[]) :
    sideStream p rs=[] := by
  induction rs generalizing p with
  | nil=>rfl
  | cons r rs ih=>
    simp [sideStream,sidePrices,h r (by simp),ih (p+1) (fun r m=>h r (by simp [m]))]

theorem source_rows_prefix_pos (us:List LayerUnit) (i k:Nat) :
    (sourcePos us (i+k):Int)=sourcePos us i+(layerRows ((us.drop i).take k)).length := by
  unfold sourcePos
  rw [take_prefix_append_slice us i k,layer_rows_append]
  simp

theorem source_slice_origin (us:List LayerUnit) (term:Layer) (R:Nat) :
    Rows.origin (Rows.make (sourceSlice us term R))=0 := by
  change (sourcePos us 0:Int)=0
  simp [sourcePos,layerRows]

theorem source_price_side (us:List LayerUnit) (term:Layer) (R i:Nat) (hi:i<us.length) :
    (Rows.sideOf (sourceSlice us term R) i).Perm (sidePrices (sourcePos us i) us[i].station) := by
  let ds:=sourceSide us i
  have v:Rows.sideOf (sourceSlice us term R) i=ds.map (fun j:Nat=>(sourcePos us i:Int)+j) := by
    unfold Rows.sideOf
    change (List.range' 0 ds.length).map _=_
    apply List.ext_getElem
    · simp
    · intro j jh hk
      simp only [List.getElem_map,List.getElem_range',Nat.zero_add,Nat.mul_one,Nat.one_mul]
      have jl:j<ds.length:=by simpa using jh
      have h:=source_depth_delta (term:=term) (R:=R) us i j jl
      change (sourcePos us i:Int)+((sourceSlice us term R).depth i (j+1)-(sourceSlice us term R).depth i j)=_
      rw [h]
  rw [v]
  unfold sidePrices
  have p:=List.mergeSort_perm ((us[i]?.map fun u=>u.station.side).getD []) (fun a b:Nat=>decide (a≤b))
  have m:ds.Perm us[i].station.side := by simpa [ds,sourceSide,List.getElem?_eq_getElem hi] using p
  exact m.map _

theorem source_side_unit_stream (us:List LayerUnit) (term:Layer) (R i:Nat)
    (hi:i<us.length) (real:us[i].real) :
    (Rows.sideOf (sourceSlice us term R) i).Perm (sideStream (sourcePos us i) us[i].rows) := by
  have e:=source_price_side us term R i hi
  unfold LayerUnit.rows sideStream
  rw [no_side_stream _ _ (fun r m=>(real.2.2 r m).2.2)]
  simpa using e

theorem centers_range_eq (p:Nat) (rs:List Layer) :
    (((List.range' p rs.length).filter fun j=>((rs[j-p]?.map Layer.realHole).getD false)).map fun j:Nat=>(j:Int)) =
      centerPrices p rs := by
  induction rs generalizing p with
  | nil=>simp [centerPrices]
  | cons r rs ih=>
    have e:((List.range' (p+1) rs.length).filter fun j=>(((r::rs)[j-p]?.map Layer.realHole).getD false))=
      (List.range' (p+1) rs.length).filter (fun j=>((rs[j-(p+1)]?.map Layer.realHole).getD false)) := by
      apply List.filter_congr
      intro j jm
      obtain ⟨k,lt,eq⟩:=List.mem_range'.mp jm
      simp at eq
      rw [show j-p=(j-(p+1))+1 by omega]
      rfl
    rw [List.length_cons,List.range'_succ,List.filter_cons,e]
    simp only [Nat.sub_self,List.getElem?_cons_zero,Option.map_some,Option.getD_some,centerPrices]
    rw [show ((p:Int)+1)=((p+1:Nat):Int) by omega]
    cases h:r.realHole <;> simp [h,ih]

theorem source_centres_exact (us:List LayerUnit) (term:Layer) (R i:Nat) (hi:i<us.length) :
    Rows.centresOf (sourceSlice us term R) i=centerPrices (sourcePos us i) us[i].rows := by
  let p:=sourcePos us i
  let rs:=us[i].rows
  have len:sourcePos us (i+1)-p=rs.length := by rw [source_pos_step us i hi];unfold p rs;omega
  unfold Rows.centresOf
  change ((List.range' p (sourcePos us (i+1)-p)).filter _).map _=_
  rw [len,←centers_range_eq p rs]
  apply congrArg (List.map (fun j:Nat=>(j:Int)))
  apply List.filter_congr
  intro j jm
  obtain ⟨k,lt,eq⟩:=List.mem_range'.mp jm
  simp at eq
  have h:layerRows us=layerRows (us.take i)++rs++layerRows (us.drop (i+1)) := by
    have e:=layer_rows_append (us.take i) (us.drop i)
    rw [List.take_append_drop] at e
    rw [List.drop_eq_getElem_cons hi] at e
    calc
      _=layerRows (us.take i)++layerRows (us[i]::us.drop (i+1)):=e
      _=_:=by unfold layerRows; simp only [List.map_cons,List.flatten_cons,List.append_assoc];rfl
  change (((layerRows us)[j]?.map Layer.realHole).getD false)=_
  rw [h,List.append_assoc,List.getElem?_append_right (by change p≤j;omega)]
  change (((rs++layerRows (us.drop (i+1)))[j-p]?.map Layer.realHole).getD false)=_
  rw [List.getElem?_append_left (by omega : j-p<rs.length)]

#print axioms center_prices_count
#print axioms center_prices_sum
#print axioms center_prices_append
#print axioms side_stream_append
#print axioms price_list_perm_stream
#print axioms source_rows_prefix_pos
#print axioms source_price_side
#print axioms source_side_unit_stream
#print axioms centers_range_eq
#print axioms source_centres_exact


theorem source_prefix_step_rows (us:List LayerUnit) (i:Nat) (hi:i<us.length) :
    layerRows (us.take (i+1))=layerRows (us.take i)++us[i].rows := by
  rw [List.take_succ_eq_append_getElem hi,layer_rows_append]
  simp [layerRows]

theorem source_prefix_past_perm (us:List LayerUnit) (term:Layer) (R i:Nat) (hi:i≤us.length)
    (real:∀ u∈us,u.real) :
    (Rows.past (Rows.stations (sourceSlice us term R)) i).Perm
      (sideStream 0 (layerRows (us.take i))) := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    have q:=ih (by omega)
    have z:=source_side_unit_stream us term R i (by omega) (real us[i] (List.getElem_mem (by omega)))
    rw [source_prefix_step_rows us i (by omega),side_stream_append]
    simp only [Int.zero_add,Rows.past]
    change (Rows.join (Rows.past (Rows.stations (sourceSlice us term R)) i) (Rows.sideOf (sourceSlice us term R) i)).Perm _
    unfold Rows.join
    exact (List.merge_perm_append _).trans (q.append z)

theorem source_prefix_center_ledger (us:List LayerUnit) (term:Layer) (R i:Nat) (hi:i≤us.length) :
    (Rows.H (Rows.stations (sourceSlice us term R)) i:Int)=centerCount (layerRows (us.take i)) ∧
    Rows.F (Rows.stations (sourceSlice us term R)) 0 i=centerFee 0 (layerRows (us.take i)) := by
  induction i with
  | zero=>exact ⟨rfl,rfl⟩
  | succ i ih=>
    have q:=ih (by omega)
    have z:=source_centres_exact us term R i (by omega)
    rw [source_prefix_step_rows us i (by omega)]
    rw [←center_prices_count 0,←center_prices_sum 0,center_prices_append]
    simp only [Int.zero_add,List.length_append,Int.natCast_add,Rows.H,Rows.F,Int.zero_mul,Int.sub_zero,
      AFKernels.sum_append_int]
    change (Rows.H (Rows.stations (sourceSlice us term R)) i:Int)+(Rows.centresOf (sourceSlice us term R) i).length=_ ∧
      Rows.F (Rows.stations (sourceSlice us term R)) 0 i+(Rows.centresOf (sourceSlice us term R) i).sum=_
    rw [z,q.1,q.2,center_prices_count 0,center_prices_sum 0]
    exact ⟨rfl,rfl⟩

open AFSelection.Actual

theorem full_prices_append (p:Int) (rs ts:List Layer) :
    fullPriceList p (rs++ts)=fullPriceList p rs++fullPriceList (p+rs.length) ts := by
  simp [fullPriceList,supply_append]

theorem full_prices_cons (p:Int) (r:Layer) (rs:List Layer) :
    fullPriceList p (r::rs)=(if r.realHole then [p] else [])++sidePrices p r++fullPriceList (p+1) rs := by
  cases h:r.realHole <;> simp [fullPriceList,supplyStream,allSupply,sourcePrice,sideSource,sidePrices,h,List.append_assoc,List.map_map,Function.comp_def]

theorem full_prices_perm (p:Int) (rs:List Layer) :
    (fullPriceList p rs).Perm (centerPrices p rs++sideStream p rs) := by
  induction rs generalizing p with
  | nil=>rfl
  | cons r rs ih=>
    rw [full_prices_cons,centerPrices,sideStream]
    let cs:=if r.realHole then [p] else []
    let ss:=sidePrices p r
    let C:=centerPrices (p+1) rs
    let S:=sideStream (p+1) rs
    have a:(cs++ss++fullPriceList (p+1) rs).Perm (cs++ss++(C++S)) :=
      (List.Perm.refl _).append (ih (p+1))
    change (cs++ss++fullPriceList (p+1) rs).Perm ((cs++C)++(ss++S))
    apply a.trans
    simp only [List.append_assoc]
    exact (List.Perm.refl cs).append (by
      rw [←List.append_assoc,←List.append_assoc C ss S]
      exact (List.perm_append_comm (l₁:=ss) (l₂:=C)).append (List.Perm.refl S))

theorem source_both_perm (us:List LayerUnit) (term:Layer) (R i:Nat) (hi:i<us.length)
    (real:us[i].real) :
    (Rows.both (Rows.stations (sourceSlice us term R)) i).Perm
      (fullPriceList (sourcePos us i) us[i].rows) := by
  have a:=source_centres_exact us term R i hi
  have b:=source_side_unit_stream us term R i hi real
  have c:=full_prices_perm (sourcePos us i) us[i].rows
  unfold Rows.both Rows.join
  change (List.merge (Rows.centresOf (sourceSlice us term R) i) (Rows.sideOf (sourceSlice us term R) i) Rows.cmp).Perm _
  have ap:(Rows.centresOf (sourceSlice us term R) i).Perm (centerPrices (sourcePos us i) us[i].rows):=by rw [a]
  exact (List.merge_perm_append _).trans ((ap.append b).trans c.symm)

theorem source_window_perm (us:List LayerUnit) (term:Layer) (R i k:Nat) (hi:i+k≤us.length)
    (real:∀ u∈us,u.real) :
    (Rows.window (Rows.stations (sourceSlice us term R)) i k).Perm
      (fullPriceList (sourcePos us i) (layerRows ((us.drop i).take k))) := by
  induction k with
  | zero=>simp [Rows.window,layerRows,fullPriceList,supplyStream]
  | succ k ih=>
    have a:=ih (by omega)
    have j:i+k<us.length:=by omega
    have kl:k<(us.drop i).length:=by simp;omega
    have h:layerRows ((us.drop i).take (k+1))=layerRows ((us.drop i).take k)++us[i+k].rows := by
      rw [List.take_succ_eq_append_getElem kl,layer_rows_append]
      simp [layerRows,List.getElem_drop]
    rw [h,full_prices_append,←source_rows_prefix_pos us i k,Rows.window]
    have b:=source_both_perm us term R (i+k) j (real us[i+k] (List.getElem_mem _))
    unfold Rows.join
    exact (List.merge_perm_append _).trans (a.append b)

#print axioms source_prefix_past_perm
#print axioms source_prefix_center_ledger
#print axioms full_prices_perm
#print axioms source_both_perm
#print axioms source_window_perm


def rowPrefix (us:List LayerUnit) (i:Nat) := layerRows (us.take i)
def rowWindow (us:List LayerUnit) (R i:Nat) := layerRows ((us.drop i).take (if i=R then 0 else min 6 (us.length-i)))
def rowWindowPrices (us:List LayerUnit) (R i:Nat) :=
  AFSelection.sortInt (fullPriceList (rowPrefix us i).length (rowWindow us R i))

theorem source_prefix_side_equal (us:List LayerUnit) (term:Layer) (R i:Nat)
    (hi:i≤us.length) (real:∀ u∈us,u.real)
    (sorted:∀ r∈rowPrefix us i,r.side.Pairwise (·≤·))
    (sa:Rows.Sorted (Rows.past (Rows.stations (sourceSlice us term R)) i)) :
    Rows.past (Rows.stations (sourceSlice us term R)) i=AFPrice.priceList 0 (rowPrefix us i) := by
  apply List.Perm.eq_of_sorted (fun a b _ _ h1 h2=>Int.le_antisymm h1 h2)
  · exact relative_order _ 0 sa |> fun h=>by simpa [relativePrices] using h
  · exact priceList_sorted 0 _ sorted
  · exact (source_prefix_past_perm us term R i hi real).trans (price_list_perm_stream 0 _).symm

theorem source_window_equal (us:List LayerUnit) (term:Layer) (R i:Nat)
    (hi:i≤us.length) (real:∀ u∈us,u.real)
    (sa:Rows.Sorted (Rows.win (Rows.make (sourceSlice us term R)) i)) :
    Rows.win (Rows.make (sourceSlice us term R)) i=rowWindowPrices us R i := by
  let k:=if i=R then 0 else min 6 (us.length-i)
  have b:i+k≤us.length:=by unfold k;split <;> omega
  have a:=source_window_perm us term R i k b real
  apply List.Perm.eq_of_sorted (fun a b _ _ h1 h2=>Int.le_antisymm h1 h2)
  · exact relative_order _ 0 sa |> fun h=>by simpa [relativePrices] using h
  · exact AFSelection.sortInt_sorted _
  · exact a.trans (AFSelection.sortInt_perm _).symm

theorem source_row_relative_match (us:List LayerUnit) (term:Layer) (R i:Nat) (u:Int) (virt:Bool)
    (hi:i≤us.length) (real:∀ v∈us,v.real)
    (sorted:∀ r∈rowPrefix us i,r.side.Pairwise (·≤·))
    (h:Rows.Good (Rows.row (Rows.make (sourceSlice us term R)) i u virt)) :
    AFHighActual.RowMatch (Rows.req (Rows.row (Rows.make (sourceSlice us term R)) i u virt))
      (rowPrefix us i) (rowWindowPrices us R i) := by
  let b:=Rows.make (sourceSlice us term R)
  let r:=Rows.row b i u virt
  have o:Rows.origin b=0:=source_slice_origin us term R
  have d:r.d=(rowPrefix us i).length:=by
    change (sourcePos us i:Int)-Rows.origin b=_
    rw [o]
    rfl
  have e:=source_prefix_center_ledger us term R i hi
  have H:r.H=centerCount (rowPrefix us i):=e.1
  have F:r.F=centerFee 0 (rowPrefix us i):=by
    change Rows.F (Rows.stations (sourceSlice us term R)) (Rows.origin b) i=_
    rw [o]
    exact e.2
  have G:relativePrices r.past r.origin=priceList 0 (rowPrefix us i) := by
    change relativePrices (Rows.past (Rows.stations (sourceSlice us term R)) i) (Rows.origin b)=_
    rw [o]
    simpa [relativePrices] using source_prefix_side_equal us term R i hi real sorted h.old.sorted
  have W:relativePrices r.next r.origin=rowWindowPrices us R i:=by
    change relativePrices (Rows.win b i) (Rows.origin b)=_
    rw [o]
    simpa [relativePrices] using source_window_equal us term R i hi real h.new.sorted
  exact row_relative_match r h (rowPrefix us i) (rowWindowPrices us R i) d H F G W

open P2775Temporal P2775Tree P2775Concrete P2775Staged

theorem layout_row_match {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (t:Ticket) (i:Nat) (u:Int) (virt:Bool)
    (hi:i≤(L.units.drop t.2.2.1).length)
    (h:Rows.Good (Rows.row (Rows.make (layoutSlice L t)) i u virt)) :
    AFHighActual.RowMatch (Rows.req (Rows.row (Rows.make (layoutSlice L t)) i u virt))
      (rowPrefix (L.units.drop t.2.2.1) i)
      (rowWindowPrices (L.units.drop t.2.2.1) (t.2.2.2-t.2.2.1) i) := by
  apply source_row_relative_match _ _ _ _ _ _ hi
  · intro v vm
    exact L.unitsReal v (List.mem_of_mem_drop vm)
  · apply AFHighDispatch.source_sorted_rows vs va
    intro r rm
    have e:layerRows ((L.units.drop t.2.2.1).take i)++layerRows ((L.units.drop t.2.2.1).drop i)
        =layerRows (L.units.drop t.2.2.1):=by rw [←layer_rows_append,List.take_append_drop]
    have m:r∈layerRows (L.units.drop t.2.2.1):=by rw [←e];exact List.mem_append_left _ rm
    have sub:=source_remaining_sublist L t.2.2.1 0
    unfold sourceRemaining at sub
    have rmem:r∈L.rows:=sub.subset (by simpa [m] using (List.mem_append_left [L.terminal] m : r∈layerRows (L.units.drop t.2.2.1)++[L.terminal]))
    rw [←eq]
    exact rmem
  · exact h

#print axioms source_prefix_side_equal
#print axioms source_window_equal
#print axioms source_row_relative_match
#print axioms layout_row_match

end P2775Temporal.AFBridge