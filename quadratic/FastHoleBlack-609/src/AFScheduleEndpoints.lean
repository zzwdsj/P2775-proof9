import AFExactCausalLedger
namespace P2775Temporal.AFBridge

theorem partition_covers {N : Nat} {bs : List SchedBlock} (p:BlockPartition N bs)
    (i:Nat) (hi:i<N) : ∃ b∈bs,b.first≤i ∧ i<b.last := by
  induction p with
  | nil=>omega
  | @next first last w bs p lt ih=>
    by_cases a:i<first
    · obtain ⟨b,bm,x,y⟩:=ih a
      exact ⟨b,by simp [bm],x,y⟩
    · exact ⟨⟨first,last,w⟩,by simp,by dsimp;omega,hi⟩

theorem partition_next {N : Nat} {bs : List SchedBlock} (p:BlockPartition N bs)
    (b:SchedBlock) (bm:b∈bs) (later:b.last<N) :
    ∃ c∈bs,c.first=b.last := by
  induction p with
  | nil=>simp at bm
  | @next first last w bs p lt ih=>
    rcases List.mem_cons.mp bm with eq|m
    · rw [eq] at later;dsimp at later;omega
    · have r: b.last≤first := ((partition_bounds p) b m).2
      by_cases small:b.last<first
      · obtain ⟨c,cm,eq⟩:=ih m small
        exact ⟨c,by simp [cm],eq⟩
      · exact ⟨⟨first,last,w⟩,by simp,by dsimp;omega⟩

theorem natural_unit_singleton (K B : Nat) (xs : List SchedUnit) (kb:K≤B)
    (i:Nat) (u:SchedUnit) (hi:i<xs.length) (hu:xs[i]?=some u) (nat:K≤u.T+3*u.w) :
    ∃ b∈(scheduleRun K B xs).blocks,b.first=i ∧ b.last=i+1 := by
  have p:=(schedule_partition kb xs).1
  obtain ⟨b,bm,lo,high⟩:=partition_covers p i hi
  have small:¬b.first+1<b.last := by
    intro h
    have r:=nonsingleton_regular K B xs b bm h i u lo high hu
    omega
  exact ⟨b,bm,by omega,by omega⟩

theorem natural_next_block (K B : Nat) (xs : List SchedUnit) (kb:K≤B)
    (i:Nat) (u:SchedUnit) (hn:i+1<xs.length) (hu:xs[i]?=some u)
    (nat:K≤u.T+3*u.w) :
    ∃ b∈(scheduleRun K B xs).blocks,b.first=i+1 := by
  obtain ⟨b,bm,lo,hi⟩:=natural_unit_singleton K B xs kb i u (by omega) hu nat
  have p:=(schedule_partition kb xs).1
  obtain ⟨c,cm,eq⟩:=partition_next p b bm (by omega)
  exact ⟨c,cm,by omega⟩

theorem scale_for_stock_bounds (n k : Nat) (kp:1≤k) (kn:k≤n) :
    let K:=scaleForStock n k
    K∈scaleList n ∧ 1≤K ∧ K≤k ∧ k≤min n (nextScale K-1) := by
  obtain ⟨j,K,sread,owner,lo,hi⟩:=scale_at_owner n k kp kn
  have eK:scaleForStock n k=K := by
    unfold scaleForStock
    rw [sread]
    simp [List.getD,owner]
  dsimp only
  rw [eK]
  obtain ⟨jbound,eq⟩:=List.getElem?_eq_some_iff.mp owner
  have km:K∈scaleList n:=List.mem_iff_getElem.mpr ⟨j,jbound,eq⟩
  exact ⟨km,((scale_props n).1 K km).1,lo,hi⟩

theorem end_stock_after_natural (n k : Nat) (xs : List SchedUnit)
    (kp:1≤k) (kn:k≤n) (i:Nat) (hn:i+1<xs.length)
    (u:SchedUnit) (hu:xs[i]?=some u) (small:k≤u.T+3*u.w) :
    i+1<endForStock n xs (i+1) k := by
  let K:=scaleForStock n k
  have ⟨km,kpos,klo,khi⟩:=scale_for_stock_bounds n k kp kn
  have kb:K≤budget n K:=(budget_spec n K (by omega) kpos).2.1
  obtain ⟨b,bm,eq⟩:=natural_next_block K (budget n K) xs kb i u hn hu (by omega)
  have r:=ends_at_block n K xs kpos (by omega) b bm
  have p:=((partition_bounds (schedule_partition kb xs).1) b bm).1
  unfold endForStock
  change i+1<(endsArray n K xs)[i+1]?.getD 0
  rw [←eq,r]
  simp [p]

theorem end_stock_after_closed (n k : Nat) (xs : List SchedUnit)
    (kp:1≤k) (kn:k≤n) (i e : Nat) (hi:i<xs.length) (ep:0<e)
    (read:endForStock n xs i k=e) (hn:e<xs.length) :
    e<endForStock n xs e k := by
  let K:=scaleForStock n k
  have ⟨km,kpos,klo,khi⟩:=scale_for_stock_bounds n k kp kn
  have kb:K≤budget n K:=(budget_spec n K (by omega) kpos).2.1
  have er : (endsArray n K xs)[i]?=some e := by
    unfold endForStock at read
    change ((endsArray n K xs)[i]?).getD 0=e at read
    cases h:(endsArray n K xs)[i]? with
    | none=>simp [h] at read;omega
    | some v=>simp [h] at read;simp [read]
  obtain ⟨b,bm,bi,be⟩:=ends_read_nonzero n K xs i hi kpos (by omega) e ep er
  have p:=(schedule_partition kb xs).1
  obtain ⟨c,cm,eq⟩:=partition_next p b bm (by omega)
  have r:=ends_at_block n K xs kpos (by omega) c cm
  have z:=((partition_bounds p) c cm).1
  unfold endForStock
  change e<(endsArray n K xs)[e]?.getD 0
  rw [←be,←eq,r]
  simp [z]

#print axioms partition_covers
#print axioms partition_next
#print axioms natural_unit_singleton
#print axioms natural_next_block
#print axioms scale_for_stock_bounds
#print axioms end_stock_after_natural
#print axioms end_stock_after_closed

end P2775Temporal.AFBridge