import AFOrdinarySite
import TreeCapacity
namespace P2775Temporal.AFBridge

theorem blocks_first_unique {n : Nat} {bs : List SchedBlock} (p : BlockPartition n bs) :
    bs.Pairwise (fun a b=>b.last≤a.first) := by
  induction p with
  | nil=>simp
  | next h lt ih=>
    apply List.pairwise_cons.mpr
    exact ⟨fun b m=>(partition_bounds h b m).2,ih⟩

theorem range_ticket_nodup (K width f l : Nat) :
    ((List.range' K width).map (fun k=>(K,k,f,l))).Nodup := by
  have hd : (List.range' K width).Nodup := List.nodup_range' _
  suffices ∀ ys : List Nat,ys.Nodup→(ys.map (fun k=>(K,k,f,l))).Nodup from this _ hd
  intro ys nd
  induction ys with
  | nil=>simp
  | cons x xs ih=>
    obtain ⟨no,tail⟩:=List.nodup_cons.mp nd
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih tail⟩
    intro m
    obtain ⟨k,km,e⟩:=List.mem_map.mp m
    have same:=congrArg (fun t:Ticket=>t.2.1) e
    dsimp only at same
    exact no (by simpa [same] using km)

theorem scale_tickets_nodup (n K : Nat) (xs : List SchedUnit)
    (kp : 1≤K) (kn : K≤n) :
    (scaleTickets n K xs).Nodup := by
  have kb:K≤budget n K := (budget_spec n K kn kp).2.1
  let bs:=(scheduleRun K (budget n K) xs).blocks
  have p:= (schedule_partition kb xs).1
  have order:=blocks_first_unique p
  unfold scaleTickets
  rw [List.Nodup,List.pairwise_flatMap]
  refine ⟨fun b _=>range_ticket_nodup K (spanWidth n K) b.first b.last,?_⟩
  rw [List.Pairwise.imp_mem] at order
  apply List.Pairwise.imp_mem.mpr
  apply order.imp
  intro a b e am bm t tm u um h
  obtain ⟨k,km,rfl⟩:=List.mem_map.mp tm
  obtain ⟨l,lm,ue⟩:=List.mem_map.mp um
  rw [←ue] at h
  have f:=congrArg (fun t:Ticket=>t.2.2.1) h
  dsimp only at f
  have ba:=partition_bounds p b bm
  have r:=e am bm
  omega

theorem scale_ticket_key (n K : Nat) (xs : List SchedUnit) (t : Ticket)
    (m:t∈scaleTickets n K xs) : t.1=K := by
  obtain ⟨b,bm,tm⟩:=List.mem_flatMap.mp m
  obtain ⟨k,km,rfl⟩:=List.mem_map.mp tm
  rfl

theorem scale_strict (n : Nat) :
    (scaleList n).Pairwise (fun a b=>a<b) := by
  have p:=(scale_props n).2
  rw [List.Pairwise.imp_mem] at p
  apply List.Pairwise.imp_mem.mpr
  exact p.imp (fun {a b} e am bm=>by
    have q:=e am bm
    have r:=((scale_props n).1 a am).1
    omega)

theorem all_tickets_nodup (n : Nat) (xs : List SchedUnit) :
    (allTickets n xs).Nodup := by
  unfold allTickets
  rw [List.Nodup,List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro K m
    exact scale_tickets_nodup n K xs ((scale_props n).1 K m).1 ((scale_props n).1 K m).2
  · exact (scale_strict n).imp (fun {a b} e t tm u um eq=>by
      have x:=scale_ticket_key n a xs t tm
      have y:=scale_ticket_key n b xs u um
      rw [eq] at x
      omega)

theorem ticket_first_bound (n : Nat) (xs : List SchedUnit) (t : Ticket)
    (m:t∈allTickets n xs) : t.2.2.1<t.2.2.2 ∧ t.2.2.2≤xs.length := by
  obtain ⟨K,km,tm⟩:=List.mem_flatMap.mp m
  obtain ⟨b,bm,tm⟩:=List.mem_flatMap.mp tm
  obtain ⟨k,kk,rfl⟩:=List.mem_map.mp tm
  have kb:K≤budget n K := (budget_spec n K ((scale_props n).1 K km).2 ((scale_props n).1 K km).1).2.1
  exact partition_bounds (schedule_partition kb xs).1 b bm

def actualPropagateTickets (n : Nat) (xs : List SchedUnit) (active : Ticket→Bool) :=
  (List.range xs.length).flatMap fun i=>
    (allTickets n xs).filter fun t=>decide (t.2.2.1=i ∧ t.2.2.1+1<t.2.2.2) && active t

theorem actual_propagate_nodup (n : Nat) (xs : List SchedUnit) (active : Ticket→Bool) :
    (actualPropagateTickets n xs active).Nodup := by
  unfold actualPropagateTickets
  rw [List.Nodup,List.pairwise_flatMap]
  refine ⟨fun i _=>(List.Pairwise.filter _ (all_tickets_nodup n xs)),?_⟩
  exact List.pairwise_lt_range.imp (fun {i j} lt t tm u um e=>by
    have a:=(List.mem_filter.mp tm).2
    have b:=(List.mem_filter.mp um).2
    simp at a b
    rw [e] at a
    omega)

theorem actual_propagate_iff (n : Nat) (xs : List SchedUnit) (active : Ticket→Bool) (t : Ticket) :
    t∈actualPropagateTickets n xs active ↔
      t∈allTickets n xs ∧ t.2.2.1+1<t.2.2.2 ∧ active t=true := by
  constructor
  · intro m
    obtain ⟨i,im,tm⟩:=List.mem_flatMap.mp m
    obtain ⟨a,b⟩:=List.mem_filter.mp tm
    simp at b
    exact ⟨a,b.1.2,b.2⟩
  · rintro ⟨tm,lt,active⟩
    have cap:=ticket_first_bound n xs t tm
    exact List.mem_flatMap.mpr ⟨t.2.2.1,List.mem_range.mpr (by omega),
      List.mem_filter.mpr ⟨tm,by simp [lt,active]⟩⟩

theorem scale_loop_next_pairwise (n fuel K : Nat) (kp : 1≤K) :
    (scaleLoop n fuel K).Pairwise (fun a b=>nextScale a≤b) := by
  induction fuel generalizing K with
  | zero=>simp [scaleLoop]
  | succ f ih=>
    rw [scaleLoop]
    split
    · apply List.pairwise_cons.mpr
      have k:=next_scale_double K
      exact ⟨fun x m=>((scale_loop_props n f (nextScale K) (by omega)).1 x m).1,
        ih (nextScale K) (by omega)⟩
    · simp

theorem scale_loop_covers (n fuel K k : Nat) (kp : 1≤K) (kk:K≤k) (kn:k≤n)
    (enough:n-K+1≤fuel) :
    ∃ a∈scaleLoop n fuel K,a≤k ∧ k≤min n (nextScale a-1) := by
  induction fuel generalizing K with
  | zero=>omega
  | succ f ih=>
    rw [scaleLoop,if_pos (by omega : K≤n)]
    by_cases small:k<nextScale K
    · exact ⟨K,by simp,kk,by omega⟩
    · have q:=next_scale_double K
      obtain ⟨a,m,low,high⟩:=ih (nextScale K) (by omega) (by omega) (by omega)
      exact ⟨a,by simp [m],low,high⟩

theorem scale_owner_exists (n k : Nat) (kp : 1≤k) (kn:k≤n) :
    ∃ a∈scaleList n,a≤k ∧ k≤min n (nextScale a-1) :=
  scale_loop_covers n (n+1) 1 k (by decide) kp kn (by omega)

theorem scale_pair_incompatible (n k : Nat) (K L : Nat) (km:K∈scaleList n) (lm:L∈scaleList n)
    (ne:K≠L) (a:K≤k ∧ k≤min n (nextScale K-1))
    (b:L≤k ∧ k≤min n (nextScale L-1)) : False := by
  have order:=scale_loop_next_pairwise n (n+1) 1 (by decide)
  change (scaleList n).Pairwise _ at order
  have pair (ys : List Nat) (h : ys.Pairwise (fun a b=>nextScale a≤b))
      (km:K∈ys) (lm:L∈ys) : nextScale K≤L ∨ nextScale L≤K := by
    induction ys with
    | nil=>simp at km
    | cons x xs ih=>
      obtain ⟨head,tail⟩:=List.pairwise_cons.mp h
      rcases List.mem_cons.mp km with rfl|m
      · rcases List.mem_cons.mp lm with rfl|l
        · contradiction
        · exact Or.inl (head L l)
      · rcases List.mem_cons.mp lm with rfl|l
        · exact Or.inr (head K m)
        · exact ih tail m l
  rcases pair _ order km lm with h|h <;> omega

theorem scale_owner_unique (n k : Nat) (K L : Nat) (km:K∈scaleList n) (lm:L∈scaleList n)
    (a:K≤k ∧ k≤min n (nextScale K-1))
    (b:L≤k ∧ k≤min n (nextScale L-1)) : K=L := by
  by_cases eq:K=L
  · exact eq
  · exact False.elim (scale_pair_incompatible n k K L km lm eq a b)

theorem inventory_in_span (n K k : Nat) (kp:1≤K) (kn:K≤n) :
    k∈List.range' K (spanWidth n K) ↔ K≤k ∧ k≤min n (nextScale K-1) := by
  have q:=next_scale_double K
  have hi : K≤min n (nextScale K-1) := by omega
  unfold spanWidth
  rw [List.mem_range']
  constructor
  · rintro ⟨i,im,e⟩
    simp at e
    omega
  · rintro ⟨lo,hi'⟩
    exact ⟨k-K,by omega,by simp; omega⟩

#print axioms blocks_first_unique
#print axioms range_ticket_nodup
#print axioms scale_tickets_nodup
#print axioms scale_ticket_key
#print axioms scale_strict
#print axioms all_tickets_nodup
#print axioms ticket_first_bound
#print axioms actual_propagate_nodup
#print axioms actual_propagate_iff
#print axioms scale_loop_next_pairwise
#print axioms scale_loop_covers
#print axioms scale_owner_exists
#print axioms scale_owner_unique
#print axioms inventory_in_span

def writeNatCells (a : Array Nat) (ws : List (Nat×Nat)) :=
  ws.foldl (fun a (i,v)=>a.setIfInBounds i v) a

theorem write_nat_size (a : Array Nat) (ws : List (Nat×Nat)) :
    (writeNatCells a ws).size=a.size := by
  induction ws generalizing a with
  | nil=>rfl
  | cons w ws ih=>
    change (writeNatCells (a.setIfInBounds w.1 w.2) ws).size=a.size
    rw [ih,Array.size_setIfInBounds]

theorem write_nat_absent (a : Array Nat) (ws : List (Nat×Nat)) (j : Nat)
    (nonehere:∀ w∈ws,w.1≠j) :
    (writeNatCells a ws)[j]?=a[j]? := by
  induction ws generalizing a with
  | nil=>rfl
  | cons w ws ih=>
    change (writeNatCells (a.setIfInBounds w.1 w.2) ws)[j]?=_
    rw [ih _ (fun w m=>nonehere w (by simp [m])),Array.getElem?_setIfInBounds,
      if_neg (nonehere w (by simp))]

theorem write_nat_same (a : Array Nat) (ws : List (Nat×Nat)) (j v : Nat)
    (bound:j<a.size) (mem:(j,v)∈ws) (consistent:∀ w∈ws,w.1=j→w.2=v) :
    (writeNatCells a ws)[j]?=some v := by
  induction ws generalizing a with
  | nil=>simp at mem
  | cons w ws ih=>
    let a':=a.setIfInBounds w.1 w.2
    change (writeNatCells a' ws)[j]?=some v
    rcases List.mem_cons.mp mem with h|h
    · by_cases later:(j,v)∈ws
      · exact ih a' (by simp [a',Array.size_setIfInBounds,bound]) later
          (fun w m=>consistent w (by simp [m]))
      · have no:∀ u∈ws,u.1≠j := by
          intro u m e
          have eq:=consistent u (by simp [m]) e
          have both:u=(j,v) := Prod.ext e eq
          exact later (by simpa [both] using m : (j,v)∈ws)
        rw [write_nat_absent _ _ _ no]
        simp [a',←h,Array.getElem?_setIfInBounds,bound]
    · exact ih a' (by simp [a',Array.size_setIfInBounds,bound]) h
        (fun w m=>consistent w (by simp [m]))

def endsWrites (n K : Nat) (xs : List SchedUnit) :=
  (scheduleRun K (budget n K) xs).blocks.map fun b=>(b.first,b.last)

def endsArray (n K : Nat) (xs : List SchedUnit) :=
  writeNatCells (Array.replicate xs.length 0) (endsWrites n K xs)

theorem block_start_unique {N : Nat} {bs : List SchedBlock} (p : BlockPartition N bs)
    (a b : SchedBlock) (am:a∈bs) (bm:b∈bs) (eq:a.first=b.first) : a=b := by
  induction p with
  | nil=>simp at am
  | next h lt ih=>
    rcases List.mem_cons.mp am with rfl|am <;> rcases List.mem_cons.mp bm with rfl|bm
    · rfl
    · have e:=partition_bounds h b bm
      dsimp only at eq
      omega
    · have e:=partition_bounds h a am
      dsimp only at eq
      omega
    · exact ih am bm

theorem ends_at_block (n K : Nat) (xs : List SchedUnit) (kp:1≤K) (kn:K≤n)
    (b : SchedBlock) (m:b∈(scheduleRun K (budget n K) xs).blocks) :
    (endsArray n K xs)[b.first]?=some b.last := by
  have kb:K≤budget n K := (budget_spec n K kn kp).2.1
  have part:=(schedule_partition kb xs).1
  have lim:=partition_bounds part b m
  unfold endsArray
  apply write_nat_same
  · simp [Array.size_replicate]
    omega
  · exact List.mem_map.mpr ⟨b,m,rfl⟩
  · intro w wm eq
    obtain ⟨c,cm,rfl⟩:=List.mem_map.mp wm
    have e:=block_start_unique part c b cm m eq
    rw [e]

theorem ends_no_block (n K : Nat) (xs : List SchedUnit) (i : Nat)
    (hi:i<xs.length)
    (h:∀ b∈(scheduleRun K (budget n K) xs).blocks,b.first≠i) :
    (endsArray n K xs)[i]?=some 0 := by
  unfold endsArray
  rw [write_nat_absent]
  · simp [Array.getElem?_replicate,hi]
  · intro w m
    obtain ⟨b,bm,rfl⟩:=List.mem_map.mp m
    exact h b bm

theorem ends_read_nonzero (n K : Nat) (xs : List SchedUnit) (i : Nat) (hi:i<xs.length)
    (kp:1≤K) (kn:K≤n) (v : Nat) (hv:0<v) (h:(endsArray n K xs)[i]?=some v) :
    ∃ b∈(scheduleRun K (budget n K) xs).blocks,b.first=i ∧ b.last=v := by
  by_cases ex:∃ b∈(scheduleRun K (budget n K) xs).blocks,b.first=i
  · obtain ⟨b,bm,eq⟩:=ex
    have e:=ends_at_block n K xs kp kn b bm
    rw [eq,h] at e
    exact ⟨b,bm,eq,(Option.some.inj e).symm⟩
  · have no:∀ b∈(scheduleRun K (budget n K) xs).blocks,b.first≠i := fun b bm eq=>ex ⟨b,bm,eq⟩
    have e:=ends_no_block n K xs i hi no
    rw [h] at e
    have z:=Option.some.inj e
    omega

def scaleWrites (n : Nat) :=
  ((scaleList n).zipIdx).flatMap fun (K,index)=>
    (List.range' K (spanWidth n K)).map fun k=>(k,index)

def scaleArray (n : Nat) := writeNatCells (Array.replicate (n+1) 0) (scaleWrites n)

theorem scale_write_facts (n : Nat) (w : Nat×Nat) (mem:w∈scaleWrites n) :
    ∃ K,(scaleList n)[w.2]?=some K ∧ K≤w.1 ∧
      w.1≤min n (nextScale K-1) := by
  obtain ⟨pair,pm,wm⟩:=List.mem_flatMap.mp mem
  rcases pair with ⟨K,j⟩
  obtain ⟨k,km,rfl⟩:=List.mem_map.mp wm
  obtain ⟨i,hi,e⟩:=List.mem_iff_getElem.mp pm
  rw [List.getElem_zipIdx] at e
  have ek:=congrArg Prod.fst e
  have ei:=congrArg Prod.snd e
  simp at ek ei
  have im : i<(scaleList n).length := by simpa using hi
  have hs:(scaleList n)[i]?=some K := by rw [List.getElem?_eq_getElem im,ek]
  rw [ei] at hs
  have kk:K∈scaleList n := List.mem_iff_getElem.mpr ⟨i,im,ek⟩
  have q:=inventory_in_span n K k ((scale_props n).1 K kk).1 ((scale_props n).1 K kk).2 |>.mp km
  exact ⟨K,hs,q.1,q.2⟩

theorem scale_index_same (n : Nat) (K : Nat) (i j : Nat)
    (hi:(scaleList n)[i]?=some K) (hj:(scaleList n)[j]?=some K) : i=j := by
  have h:=scale_strict n
  obtain ⟨ii,ei⟩:=List.getElem?_eq_some_iff.mp hi
  obtain ⟨jj,ej⟩:=List.getElem?_eq_some_iff.mp hj
  by_cases eq:i=j
  · exact eq
  · rcases Nat.lt_or_gt_of_ne eq with lt|lt
    · have e:=List.pairwise_iff_getElem.mp h i j ii jj lt
      omega
    · have e:=List.pairwise_iff_getElem.mp h j i jj ii lt
      omega

theorem scale_at_owner (n k : Nat) (kp:1≤k) (kn:k≤n) :
    ∃ j K,(scaleArray n)[k]?=some j ∧ (scaleList n)[j]?=some K ∧ K≤k ∧ k≤min n (nextScale K-1) := by
  obtain ⟨K,km,lo,hi⟩:=scale_owner_exists n k kp kn
  obtain ⟨j,jm,eq⟩:=List.mem_iff_getElem.mp km
  have jk:(scaleList n)[j]?=some K := by rw [List.getElem?_eq_getElem jm,eq]
  have pair:(K,j)∈(scaleList n).zipIdx := by
    apply List.mem_iff_getElem.mpr
    have h:j<((scaleList n).zipIdx).length:=by simpa using jm
    refine ⟨j,h,?_⟩
    rw [List.getElem_zipIdx,eq]
    simp
  have kk:k∈List.range' K (spanWidth n K) :=
    (inventory_in_span n K k ((scale_props n).1 K km).1 ((scale_props n).1 K km).2).mpr ⟨lo,hi⟩
  have mem:(k,j)∈scaleWrites n := List.mem_flatMap.mpr ⟨(K,j),pair,List.mem_map.mpr ⟨k,kk,rfl⟩⟩
  have consistent:∀ w∈scaleWrites n,w.1=k→w.2=j := by
    intro w wm e
    obtain ⟨L,lw,lo',hi'⟩:=scale_write_facts n w wm
    rw [e] at lo' hi'
    obtain ⟨ix,ex⟩:=List.getElem?_eq_some_iff.mp lw
    have lm:L∈scaleList n := List.mem_iff_getElem.mpr ⟨_,ix,ex⟩
    have id:=scale_owner_unique n k K L km lm ⟨lo,hi⟩ ⟨lo',hi'⟩
    rw [←id] at lw
    exact scale_index_same n K w.2 j lw jk
  refine ⟨j,K,?_,jk,lo,hi⟩
  unfold scaleArray
  exact write_nat_same _ _ _ _ (by simp; omega) mem consistent

#print axioms write_nat_size
#print axioms write_nat_absent
#print axioms write_nat_same
#print axioms block_start_unique
#print axioms ends_at_block
#print axioms ends_no_block
#print axioms ends_read_nonzero
#print axioms scale_write_facts
#print axioms scale_index_same
#print axioms scale_at_owner

open Scan

def scaleForStock (n k : Nat) :=
  (scaleList n).getD ((scaleArray n)[k]?.getD 0) 1

def endForStock (n : Nat) (xs : List SchedUnit) (i k : Nat) :=
  (endsArray n (scaleForStock n k) xs)[i]?.getD 0

theorem end_stock_nonzero (n : Nat) (xs : List SchedUnit) (i k e : Nat)
    (hi:i<xs.length) (kp:1≤k) (kn:k≤n) (ep:0<e) (read:endForStock n xs i k=e) :
    ∃ K∈scaleList n, ∃ b∈(scheduleRun K (budget n K) xs).blocks,
      b.first=i ∧ b.last=e ∧ K≤k ∧ k≤min n (nextScale K-1) := by
  obtain ⟨j,K,sread,owner,lo,high⟩:=scale_at_owner n k kp kn
  have eK:scaleForStock n k=K := by
    unfold scaleForStock
    rw [sread]
    simp [List.getD,owner]
  have endRead : (endsArray n K xs)[i]?=some e := by
    unfold endForStock at read
    rw [eK] at read
    cases h:(endsArray n K xs)[i]? with
    | none=>simp [h] at read; omega
    | some v=>simp [h] at read; simp [read]
  obtain ⟨jbound,eq⟩:=List.getElem?_eq_some_iff.mp owner
  have km:K∈scaleList n := List.mem_iff_getElem.mpr ⟨j,jbound,eq⟩
  have kb:=(scale_props n).1 K km
  obtain ⟨b,bm,be,bl⟩:=ends_read_nonzero n K xs i hi kb.1 kb.2 e ep endRead
  exact ⟨K,km,b,bm,be,bl,lo,high⟩

def smallStock (xs : List SchedUnit) (i : Nat) (v : Label) :=
  decide (key v.v≤((xs.map SchedUnit.T).getD i 0 : Int))

def stageEnd (n : Nat) (xs : List SchedUnit) (i : Nat) (v : Label) :=
  if smallStock xs i v then 0 else endForStock n xs i (key v.v).toNat

def ordinaryKeep (n : Nat) (xs : List SchedUnit) (wins : List Nat) (i : Nat) (v : Label) :=
  smallStock xs i v || decide (0<stageEnd n xs i v) ||
    decide (v.v.b≤(32+wins.getD i 0 : Nat))

def segmentEligible (n : Nat) (xs : List SchedUnit) (i : Nat) (v : Label) :=
  decide (i+1<stageEnd n xs i v ∧ 32<v.v.b ∧ 2≤v.v.a ∧ 0<v.v.l)

theorem keep_actual_band (n : Nat) (xs : List SchedUnit) (wins : List Nat) (len:wins.length=xs.length)
    (i : Nat) (hi:i<xs.length) (v : Label)
    (valid:Valid v.v) (kcap:key v.v≤(n:Int)) (bcap:v.v.b≤(n:Int))
    (keep:ordinaryKeep n xs wins i v=true) :
    key v.v≤((siteWidths n xs wins)[i]'(by simp [siteWidths,List.length_zipWith,len]; exact hi):Int) ∨
      v.v.b≤((siteWidths n xs wins)[i]'(by simp [siteWidths,List.length_zipWith,len]; exact hi):Int) := by
  let k:=(key v.v).toNat
  let b:=v.v.b.toNat
  have kn:0≤key v.v := by unfold key; obtain ⟨a,l,_⟩:=valid; omega
  have bn:=valid.2.2
  have eqk : (k:Int)=key v.v := Int.toNat_of_nonneg kn
  have eqb : (b:Int)=v.v.b := Int.toNat_of_nonneg bn
  have th : smallStock xs i v=true ↔ key v.v≤(xs[i].T:Int) := by
    unfold smallStock List.getD
    rw [List.getElem?_map,List.getElem?_eq_getElem hi]
    simp
  have winEq : wins.getD i 0=wins[i]'(by omega) := by
    unfold List.getD
    rw [List.getElem?_eq_getElem (by omega : i<wins.length)]
    rfl
  have condition:k≤xs[i].T ∨
      (∃ K∈scaleList n,∃ sb∈(scheduleRun K (budget n K) xs).blocks,sb.first=i ∧ k≤min n (nextScale K-1)) ∨
      b≤32+wins[i]'(by omega) := by
    unfold ordinaryKeep at keep
    simp only [Bool.or_eq_true,decide_eq_true_eq] at keep
    rcases keep with (sm|en)|bl
    · exact Or.inl (by have z:=th.mp sm; omega)
    · by_cases sm:smallStock xs i v=true
      · exact Or.inl (by have z:=th.mp sm; omega)
      · have ks:1≤k := by
          have ns:¬key v.v≤(xs[i].T:Int) := fun z=>sm (th.mpr z)
          omega
        have e:stageEnd n xs i v=endForStock n xs i k := by
          unfold stageEnd
          simp [sm,k]
        rw [e] at en
        obtain ⟨K,km,sb,bm,eq,_,_,high⟩:=end_stock_nonzero n xs i k _ hi ks (by omega) en rfl
        exact Or.inr (Or.inl ⟨K,km,sb,bm,eq,high⟩)
    · rw [winEq] at bl
      exact Or.inr (Or.inr (by omega))
  have e:=ordinary_keep_band n xs wins len i hi k b condition
  rcases e with e|e <;> omega

theorem eligible_ticket (n : Nat) (xs : List SchedUnit) (i : Nat) (v : Label)
    (hi:i<xs.length) (valid:Valid v.v) (kcap:key v.v≤(n:Int))
    (h:segmentEligible n xs i v=true) :
    ∃ t∈allTickets n xs,t.2.1=(key v.v).toNat ∧ t.2.2.1=i ∧
      t.2.2.2=stageEnd n xs i v ∧ t.2.2.1+1<t.2.2.2 := by
  let k:=(key v.v).toNat
  have kn:0≤key v.v := by unfold key; obtain ⟨a,l,_⟩:=valid; omega
  have eqk:(k:Int)=key v.v := Int.toNat_of_nonneg kn
  unfold segmentEligible at h
  simp only [decide_eq_true_eq] at h
  have sm:smallStock xs i v=false := by
    cases e:smallStock xs i v with
    | false=>rfl
    | true=>simp [stageEnd,e] at h
  have ks:1≤k := by
    by_cases b:k=0
    · unfold smallStock at sm
      simp at sm
      omega
    · omega
  obtain ⟨K,km,sb,bm,eq,be,lo,high⟩:=end_stock_nonzero n xs i k (stageEnd n xs i v)
      hi ks (by omega) (by omega) (by simp [stageEnd,sm,k])
  have kb:=(scale_props n).1 K km
  have m:k∈List.range' K (spanWidth n K) :=
    (inventory_in_span n K k kb.1 kb.2).mpr ⟨lo,high⟩
  refine ⟨(K,k,sb.first,sb.last),?_,rfl,eq,be,?_⟩
  · exact List.mem_flatMap.mpr ⟨K,km,List.mem_flatMap.mpr ⟨sb,bm,List.mem_map.mpr ⟨k,m,rfl⟩⟩⟩
  · dsimp only; omega

#print axioms end_stock_nonzero
#print axioms keep_actual_band
#print axioms eligible_ticket

open Scan
def LexLabel (a b : Label) : Prop := a.c<b.c ∨ a.c=b.c ∧ a.v.b≤b.v.b

def preferTrim (a : Label) (old : Option Label) : Option Label :=
  match old with
  | none=>some a
  | some b=>if a.c<b.c ∨ a.c=b.c ∧ a.v.b≤b.v.b then some a else some b

def trimEligible (k : Int) (v : Label) := decide (v.v.l=0 ∧ net v.v=k)

def trimStep (k : Int) (old : Option Label) (v : Label) :=
  if trimEligible k v then preferTrim v old else old

def trimBest (k : Int) (xs : List Label) :=
  xs.foldl (trimStep k) none

theorem lexLabel_trans {a b c : Label} (ab:LexLabel a b) (bc:LexLabel b c) : LexLabel a c := by
  unfold LexLabel at *; omega

theorem lexLabel_total (a b : Label) : LexLabel a b ∨ LexLabel b a := by
  unfold LexLabel; omega

theorem prefer_trim_spec (a : Label) (old : Option Label) :
    ∃ t,preferTrim a old=some t ∧ (t=a ∨ old=some t) ∧ LexLabel t a ∧
      (∀ u,old=some u→LexLabel t u) := by
  cases old with
  | none=>exact ⟨a,rfl,Or.inl rfl,by unfold LexLabel; omega,by simp⟩
  | some b=>
    by_cases h : LexLabel a b
    · refine ⟨a,by unfold LexLabel at h; simp [preferTrim,h],Or.inl rfl,by unfold LexLabel; omega,?_⟩
      intro u e; simp at e; subst u; exact h
    · have e:LexLabel b a := by unfold LexLabel at *; omega
      refine ⟨b,by unfold LexLabel at h; simp [preferTrim,h],Or.inr rfl,e,?_⟩
      intro u e; simp at e; subst u; unfold LexLabel; omega

def BestSpec (k : Int) (xs : List Label) (old : Option Label) : Prop :=
  (∀ u,old=some u→u∈xs ∧ trimEligible k u=true) ∧
  (∀ v∈xs,trimEligible k v=true→∃ u,old=some u ∧ LexLabel u v)

theorem trim_step_best (k : Int) (xs : List Label) (old : Option Label) (v : Label)
    (h : BestSpec k xs old) : BestSpec k (xs++[v]) (trimStep k old v) := by
  unfold trimStep
  split
  · rename_i eligible
    obtain ⟨u,eq,source,betterV,betterOld⟩:=prefer_trim_spec v old
    rw [eq]
    refine ⟨?_,?_⟩
    · intro w e
      have same:=Option.some.inj e
      subst w
      rcases source with rfl|m
      · exact ⟨by simp,eligible⟩
      · have e:=h.1 u m
        exact ⟨by simp [e.1],e.2⟩
    · intro w m elig
      rcases List.mem_append.mp m with m|m
      · obtain ⟨t,te,le⟩:=h.2 w m elig
        exact ⟨u,rfl,lexLabel_trans (betterOld t te) le⟩
      · simp at m
        subst w
        exact ⟨u,rfl,betterV⟩
  · rename_i no
    refine ⟨?_,?_⟩
    · intro u eq
      have e:=h.1 u eq
      exact ⟨by simp [e.1],e.2⟩
    · intro u m elig
      rcases List.mem_append.mp m with m|m
      · exact h.2 u m elig
      · simp at m; subst u; contradiction

theorem trim_fold_best (k : Int) (xs seen : List Label) (old : Option Label)
    (h : BestSpec k seen old) : BestSpec k (seen++xs) (xs.foldl (trimStep k) old) := by
  induction xs generalizing seen old with
  | nil=>simpa using h
  | cons x xs ih =>
    have e:=ih (seen++[x]) _ (trim_step_best k seen old x h)
    simpa [List.append_assoc] using e

theorem trim_best_spec (k : Int) (xs : List Label) : BestSpec k xs (trimBest k xs) := by
  have h:BestSpec k [] none:=by unfold BestSpec; simp
  have e:=trim_fold_best k xs [] none h
  simpa [trimBest] using e

def trimIndex (n : Nat) (k : Int) := ((n:Int)+k).toNat

def trimArrayStep (n : Nat) (a : Array (Option Label)) (v : Label) :=
  if v.v.l=0 then
    let j:=trimIndex n (net v.v)
    a.setIfInBounds j (preferTrim v (a[j]?.getD none))
  else a

def trimArray (n : Nat) (xs : List Label) :=
  xs.foldl (trimArrayStep n) (Array.replicate (2*n+1) none)

def trimCap (n : Nat) (xs : List Label) :=
  ∀ v∈xs,Valid v.v ∧ key v.v≤(n:Int) ∧ v.v.b≤(n:Int)

theorem trim_net_bounds (n : Nat) (v : Label) (h:Valid v.v) (kcap:key v.v≤(n:Int)) (bcap:v.v.b≤(n:Int)) :
    -(n:Int)≤net v.v ∧ net v.v≤(n:Int) := by
  unfold net key at *
  obtain ⟨a,l,b⟩:=h
  omega

theorem trim_index_cap (n : Nat) (k : Int) (bounds:-(n:Int)≤k ∧ k≤(n:Int)) :
    trimIndex n k<2*n+1 := by unfold trimIndex; omega

theorem trim_index_inj (n : Nat) (a b : Int) (al:-(n:Int)≤a) (bl:-(n:Int)≤b) :
    trimIndex n a=trimIndex n b ↔ a=b := by unfold trimIndex; omega

theorem trim_array_step_size (n : Nat) (a : Array (Option Label)) (v : Label) :
    (trimArrayStep n a v).size=a.size := by unfold trimArrayStep; split <;> simp [Array.size_setIfInBounds]

theorem trim_array_fold_exact (n : Nat) (k : Int) (xs : List Label)
    (a : Array (Option Label)) (old : Option Label) (h:trimCap n xs)
    (kb:-(n:Int)≤k ∧ k≤(n:Int)) (size:a.size=2*n+1)
    (rd:a[trimIndex n k]?=some old) :
    (xs.foldl (trimArrayStep n) a)[trimIndex n k]?=some (xs.foldl (trimStep k) old) := by
  induction xs generalizing a old with
  | nil=>exact rd
  | cons v xs ih=>
    have cap:=h v (by simp)
    have b:=trim_net_bounds n v cap.1 cap.2.1 cap.2.2
    let aq:=trimArrayStep n a v
    have sz:aq.size=2*n+1 := (trim_array_step_size n a v).trans size
    have eq:aq[trimIndex n k]?=some (trimStep k old v) := by
      unfold aq trimArrayStep trimStep trimEligible
      by_cases zero:v.v.l=0
      · rw [if_pos zero]
        change (a.setIfInBounds (trimIndex n (net v.v)) (preferTrim v (a[trimIndex n (net v.v)]?.getD none)))[trimIndex n k]?=
          some (if decide (v.v.l=0 ∧ net v.v=k) then preferTrim v old else old)
        rw [Array.getElem?_setIfInBounds]
        by_cases same:net v.v=k
        · simp [same,zero,rd,trim_index_cap n k kb,size]
        · have ne:trimIndex n (net v.v)≠trimIndex n k := fun e=>same ((trim_index_inj n _ _ b.1 kb.1).mp e)
          simp [ne,zero,same,rd]
      · simp [zero,rd]
    exact ih aq (trimStep k old v) (fun x m=>h x (by simp [m])) sz eq

theorem trim_array_exact (n : Nat) (xs : List Label) (k : Int)
    (h:trimCap n xs) (kb:-(n:Int)≤k ∧ k≤(n:Int)) :
    (trimArray n xs)[trimIndex n k]?=some (trimBest k xs) := by
  unfold trimArray trimBest
  exact trim_array_fold_exact n k xs _ none h kb (by simp)
    (by simp [Array.getElem?_replicate,trim_index_cap n k kb])

def trimKeep (n : Nat) (best : Array (Option Label)) (v : Label) : Bool :=
  match best[trimIndex n (net v.v)]?.getD none with
  | none=>true
  | some u=>decide (v.c≤u.c ∨ v.v.b<u.v.b)

def trimLabels (n : Nat) (xs : List Label) := xs.filter (trimKeep n (trimArray n xs))

theorem trim_labels_good (n : Nat) (xs : List Label) (h:trimCap n xs) :
    ∀ v∈trimLabels n xs,Valid v.v ∧ key v.v≤(n:Int) ∧ v.v.b≤(n:Int) :=
  fun v m=>h v (List.mem_filter.mp m).1

theorem trim_labels_distinct (n : Nat) (xs : List Label) (h:DistinctKeys xs) :
    DistinctKeys (trimLabels n xs) := List.Pairwise.filter _ h

theorem trim_replacement (n : Nat) (xs : List Label) (h:trimCap n xs) (v : Label) (m:v∈xs) :
    ∃ u∈trimLabels n xs,Dom u.v v.v ∧ u.c≤v.c := by
  have cap:=h v m
  have kb:=trim_net_bounds n v cap.1 cap.2.1 cap.2.2
  have exact:=trim_array_exact n xs (net v.v) h kb
  by_cases keep:trimKeep n (trimArray n xs) v=true
  · exact ⟨v,List.mem_filter.mpr ⟨m,keep⟩,by unfold Dom; omega⟩
  · unfold trimKeep at keep
    rw [exact] at keep
    cases e:trimBest (net v.v) xs with
    | none=>simp [e] at keep
    | some u=>
      simp [e] at keep
      have spec:=trim_best_spec (net v.v) xs
      have hs:=spec.1 u e
      have hu:=h u hs.1
      have ue : u.v.l=0 ∧ net u.v=net v.v := by simpa [trimEligible] using hs.2
      have read:=trim_array_exact n xs (net u.v) h (trim_net_bounds n u hu.1 hu.2.1 hu.2.2)
      have ur:trimKeep n (trimArray n xs) u=true := by
        unfold trimKeep
        rw [read,ue.2,e]
        simp
      refine ⟨u,List.mem_filter.mpr ⟨hs.1,ur⟩,?_⟩
      unfold Dom
      have vl:=cap.1.2.1
      omega

theorem trim_budget_iff (n : Nat) (xs : List Label) (h:trimCap n xs)
    (rs : List Layer) (B : Int) :
    ListBudget (trimLabels n xs) rs B ↔ ListBudget xs rs B := by
  constructor
  · rintro ⟨v,m,c,g,le⟩
    exact ⟨v,(List.mem_filter.mp m).1,c,g,le⟩
  · rintro ⟨v,m,c,g,le⟩
    obtain ⟨u,um,dom,uc⟩:=trim_replacement n xs h v m
    have uv:Valid u.v := (h u (List.mem_filter.mp um).1).1
    obtain ⟨q,ql,run⟩:=greedy_complete (greedy_sound g) uv dom
    exact ⟨u,um,q,run,by omega⟩

#print axioms lexLabel_trans
#print axioms prefer_trim_spec
#print axioms trim_step_best
#print axioms trim_fold_best
#print axioms trim_best_spec
#print axioms trim_net_bounds
#print axioms trim_index_cap
#print axioms trim_index_inj
#print axioms trim_array_fold_exact
#print axioms trim_array_exact
#print axioms trim_replacement
#print axioms trim_budget_iff

open Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

theorem read_labels_size (g : EGrid) (n task holes : Nat) :
    (readLabels g n task holes).length≤3*(task+1)*(task+1) := by
  unfold readLabels
  rw [List.length_flatMap]
  have h : ∀ l∈List.range (min n (task+1)),
      ((List.range (min (n-l) (task-l+1))).flatMap fun a=>
        (List.range (min 3 (holes+1))).filterMap fun b=>(getE g ⟨l,a,b⟩).map (fun c=>Label.mk ⟨a,l,b⟩ c)).length≤3*(task+1) := by
    intro l lm
    rw [List.length_flatMap]
    have e:=map_sum_mono (List.range (min (n-l) (task-l+1))) (fun a=>((List.range (min 3 (holes+1))).filterMap fun b=>(getE g ⟨l,a,b⟩).map (fun c=>Label.mk ⟨a,l,b⟩ c)).length)
      (fun _=>3) (fun a am=>by
        have q:=List.length_filterMap_le (fun b=>(getE g ⟨l,a,b⟩).map (fun c=>Label.mk ⟨a,l,b⟩ c)) (List.range (min 3 (holes+1)))
        rw [List.length_range] at q
        dsimp only
        omega)
    rw [sum_const,List.length_range] at e
    omega
  have q:=map_sum_mono (List.range (min n (task+1))) _ (fun _=>3*(task+1)) h
  rw [sum_const,List.length_range] at q
  have r:=Nat.mul_le_mul_left (3*(task+1)) (Nat.min_le_right n (task+1))
  exact Nat.le_trans q r

theorem whole_fast_labels_size (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (va : ValidHoles T.cutTree A) :
    (wholeFastLabels G s A).length≤3*(T.vertices.length+1)*(T.vertices.length+1) := by
  have c:=Scan.capacity_totals (A:=A) vs va
  dsimp only at c
  have e:=read_labels_size (wholeFastE G s A) (entryN T s A)
    ((rows T s A).map targets).sum ((rows T s A).map holes).sum
  have q:=Nat.mul_le_mul (Nat.mul_le_mul_left 3 (show ((rows T s A).map targets).sum+1≤T.vertices.length+1 by omega))
    (show ((rows T s A).map targets).sum+1≤T.vertices.length+1 by omega)
  exact Nat.le_trans e q

#print axioms read_labels_size
#print axioms whole_fast_labels_size

end P2775Temporal.AFBridge