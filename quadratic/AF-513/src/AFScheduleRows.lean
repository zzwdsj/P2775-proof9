import AFSchedule
namespace P2775Temporal.AFBridge

def pref (xs : List Nat) (i : Nat) := (xs.take i).sum

theorem pref_mono (xs : List Nat) {a b : Nat} (h : a≤b) : pref xs a≤pref xs b := by
  induction xs generalizing a b with
  | nil=>simp [pref]
  | cons x xs ih=>
    cases a with
    | zero=>simp [pref]
    | succ a=>
      cases b with
      | zero=>omega
      | succ b=>
        simp only [pref,List.take_succ_cons,List.sum_cons]
        have e:=ih (show a≤b by omega)
        exact Nat.add_le_add_left e x

theorem pref_interval_ge (xs : List Nat) (positive : ∀ x∈xs,1≤x)
    {a b : Nat} (ab : a≤b) (bn : b≤xs.length) :
    b-a≤pref xs b-pref xs a := by
  induction xs generalizing a b with
  | nil=>simp at bn; omega
  | cons x xs ih=>
    cases b with
    | zero=>simp at ab; simp [ab]
    | succ b=>
      have b' : b≤xs.length := by simp at bn; omega
      have h:=positive x (by simp)
      have hp:∀ z∈xs,1≤z := fun z m=>positive z (by simp [m])
      cases a with
      | zero=>
        have e:=ih hp (show 0≤b by omega) b'
        simp [pref] at e ⊢
        omega
      | succ a=>
        have e:=ih hp (show a≤b by omega) b'
        simp [pref] at e ⊢
        omega

def intervalMass (xs : List Nat) (l r : Nat) := pref xs r-pref xs l

theorem partition_interval {n : Nat} {bs : List SchedBlock} (p : BlockPartition n bs)
    (xs : List Nat) :
    (bs.map (fun b=>intervalMass xs b.first b.last)).sum=pref xs n := by
  induction p with
  | nil=>simp [pref]
  | next h lt ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    unfold intervalMass
    have e:=pref_mono xs (Nat.le_of_lt lt)
    omega

theorem partition_bounds {n : Nat} {bs : List SchedBlock} (p : BlockPartition n bs) :
    ∀ b∈bs,b.first<b.last ∧ b.last≤n := by
  induction p with
  | nil=>simp
  | next h lt ih =>
    intro b m
    rcases List.mem_cons.mp m with rfl|m
    · simp; exact lt
    · have e:=ih b m
      exact ⟨e.1,Nat.le_trans e.2 (Nat.le_of_lt lt)⟩

def exactMassInv (seen : List Nat) (a : ScheduleAcc) : Prop :=
  a.i=seen.length ∧ a.start≤a.i ∧ a.weight=intervalMass seen a.start a.i ∧
  (∀ b∈a.blocks,b.first≤b.last ∧ b.last≤a.start ∧ b.weight=intervalMass seen b.first b.last)

theorem exact_cut (seen : List Nat) (a : ScheduleAcc) (h : exactMassInv seen a) :
    exactMassInv seen a.cut := by
  obtain ⟨i,le,w,bl⟩:=h
  unfold ScheduleAcc.cut
  split
  · exact ⟨i,le,w,bl⟩
  · refine ⟨i,Nat.le_refl _,by simp [intervalMass],?_⟩
    intro b m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨le,Nat.le_refl _,w⟩
    · have e:=bl b m
      exact ⟨e.1,Nat.le_trans e.2.1 le,e.2.2⟩

theorem exact_add (seen : List Nat) (a : ScheduleAcc) (u : SchedUnit)
    (h : exactMassInv seen a) : exactMassInv (seen++[u.w]) (a.add u) := by
  obtain ⟨i,le,w,bl⟩:=h
  have eq : ∀ j≤seen.length,pref (seen++[u.w]) j=pref seen j := by
    intro j hj; unfold pref; rw [List.take_append_of_le_length hj]
  have full : pref (seen++[u.w]) (a.i+1)=pref seen a.i+u.w := by
    unfold pref
    rw [i,List.take_append,List.take_length]
    simp [Scan.Phys.sum_append]
  unfold exactMassInv ScheduleAcc.add
  dsimp only
  refine ⟨by simp [i],by omega,?_,?_⟩
  · unfold intervalMass at w ⊢
    rw [full,eq a.start (by omega),w]
    have e:=pref_mono seen le
    omega
  · intro b mem
    have e:=bl b mem
    refine ⟨e.1,e.2.1,?_⟩
    rw [e.2.2]
    unfold intervalMass
    rw [eq b.last (by omega),eq b.first (by omega)]

theorem exact_step (K B : Nat) (seen : List Nat) (a : ScheduleAcc) (u : SchedUnit)
    (h : exactMassInv seen a) : exactMassInv (seen++[u.w]) (scheduleStep K B a u) := by
  unfold scheduleStep
  split
  · exact exact_cut _ _ (exact_add _ _ _ (exact_cut _ _ h))
  · split
    · exact exact_add _ _ _ (exact_cut _ _ h)
    · exact exact_add _ _ _ h

theorem exact_fold (K B : Nat) (xs : List SchedUnit) (seen : List Nat)
    (a : ScheduleAcc) (h : exactMassInv seen a) :
    exactMassInv (seen++xs.map SchedUnit.w) (xs.foldl (scheduleStep K B) a) := by
  induction xs generalizing seen a with
  | nil=>simpa using h
  | cons u xs ih=>
    have e:=ih (seen++[u.w]) (scheduleStep K B a u) (exact_step K B seen a u h)
    simpa [List.append_assoc] using e

theorem exact_schedule (K B : Nat) (xs : List SchedUnit) :
    exactMassInv (xs.map SchedUnit.w) (scheduleRun K B xs) := by
  have h : exactMassInv [] scheduleEmpty := by simp [exactMassInv,scheduleEmpty,intervalMass,pref]
  have e:=exact_fold K B xs [] scheduleEmpty h
  apply exact_cut
  simpa using e

theorem block_length_mass (K B : Nat) (xs : List SchedUnit) (positive : ∀ u∈xs,1≤u.w)
    (b : SchedBlock) (m : b∈(scheduleRun K B xs).blocks) :
    b.last-b.first≤b.weight := by
  have ex:=exact_schedule K B xs
  have e:=ex.2.2.2 b m
  have hp:∀ w∈xs.map SchedUnit.w,1≤w := by
    intro w mem; obtain ⟨u,hu,rfl⟩:=List.mem_map.mp mem; exact positive u hu
  rw [e.2.2]
  exact pref_interval_ge _ hp e.1 (by have f:=ex.2.1; have g:=ex.1; omega)

#print axioms pref_mono
#print axioms pref_interval_ge
#print axioms partition_interval
#print axioms partition_bounds
#print axioms exact_cut
#print axioms exact_add
#print axioms exact_step
#print axioms exact_fold
#print axioms exact_schedule
#print axioms block_length_mass

def buildPast (b : SchedBlock) :=
  if b.last=b.first+1 then 0 else (b.last-b.first+1)*(b.weight+1)

theorem build_past_bound (K B : Nat) (xs : List SchedUnit)
    (kb : K≤B) (positive : ∀ u∈xs,1≤u.w)
    (b : SchedBlock) (m : b∈(scheduleRun K B xs).blocks) :
    buildPast b≤4*B*b.weight := by
  have s:=schedule_partition kb xs
  have e:=partition_bounds s.1 b m
  have len:=block_length_mass K B xs positive b m
  unfold buildPast
  split
  · omega
  · rename_i h
    have weight : b.weight≤B := by
      rcases s.2.2 b m with t|t
      · contradiction
      · exact t
    have w : 1≤b.weight := by omega
    have p:=Nat.mul_le_mul (show b.last-b.first+1≤2*b.weight by omega)
      (show b.weight+1≤2*B by omega)
    exact Nat.le_trans p (by rw [show 2*b.weight*(2*B)=4*B*b.weight by
      calc
        _=B*(b.weight*(2*2)) := by ac_rfl
        _=_ := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]]; exact Nat.le_refl _)

theorem all_build_past (n : Nat) (xs : List SchedUnit)
    (m : (xs.map SchedUnit.w).sum≤n) (positive : ∀ u∈xs,1≤u.w) :
    ((scaleList n).map fun K=>((scheduleRun K (budget n K) xs).blocks.map buildPast).sum).sum≤24*n*n := by
  have atK : ∀ K∈scaleList n,
    ((scheduleRun K (budget n K) xs).blocks.map buildPast).sum≤4*n*budget n K := by
    intro K mem
    have kb:K≤budget n K := (budget_spec n K ((scale_props n).1 K mem).2 ((scale_props n).1 K mem).1).2.1
    have e:=map_sum_mono (scheduleRun K (budget n K) xs).blocks buildPast
      (fun b=>4*budget n K*b.weight) (build_past_bound K (budget n K) xs kb positive)
    rw [map_sum_mul,(schedule_partition kb xs).2.1] at e
    have q:=Nat.mul_le_mul_left (4*budget n K) m
    exact Nat.le_trans e (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using q)
  have e:=map_sum_mono (scaleList n) _ (fun K=>4*n*budget n K) atK
  rw [map_sum_mul] at e
  have q:=Nat.mul_le_mul_left (4*n) (budget_sum n)
  exact Nat.le_trans e (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using q)

def buildWindow (windows : List Nat) (b : SchedBlock) :=
  if b.last=b.first+1 then 0 else intervalMass windows b.first b.last

theorem all_build_window (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (m : wins.sum≤6*n) (len : wins.length=xs.length) :
    ((scaleList n).map fun K=>((scheduleRun K (budget n K) xs).blocks.map (buildWindow wins)).sum).sum≤12*n*n := by
  have atK : ∀ K∈scaleList n,
    ((scheduleRun K (budget n K) xs).blocks.map (buildWindow wins)).sum≤6*n := by
    intro K mem
    have kb:K≤budget n K := (budget_spec n K ((scale_props n).1 K mem).2 ((scale_props n).1 K mem).1).2.1
    have part:=(schedule_partition kb xs).1
    have e:=map_sum_mono (scheduleRun K (budget n K) xs).blocks (buildWindow wins)
      (fun b=>intervalMass wins b.first b.last) (fun b _=>by change buildWindow wins b≤intervalMass wins b.first b.last; unfold buildWindow; split <;> omega)
    rw [partition_interval part wins,←len] at e
    simp [pref] at e
    exact Nat.le_trans e m
  have e:=map_sum_mono (scaleList n) _ (fun _=>6*n) atK
  have sum_const (a : Nat) (xs : List Nat) : (xs.map (fun _=>a)).sum=a*xs.length := by
    induction xs with
    | nil=>simp
    | cons k xs ih=>simp [ih,Nat.mul_add]; omega
  rw [sum_const] at e
  have q:=Nat.mul_le_mul_left (6*n) (scale_length n)
  exact Nat.le_trans e (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using q)

theorem entire_shared_rows (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (m : (xs.map SchedUnit.w).sum≤n) (positive : ∀ u∈xs,1≤u.w)
    (win : wins.sum≤6*n) (len : wins.length=xs.length) :
    ((scaleList n).map fun K=>((scheduleRun K (budget n K) xs).blocks.map
        (fun b=>buildPast b+buildWindow wins b)).sum).sum≤36*n*n := by
  have r:=all_build_past n xs m positive
  have s:=all_build_window n xs wins win len
  have eq : ∀ K, ((scheduleRun K (budget n K) xs).blocks.map
       (fun b=>buildPast b+buildWindow wins b)).sum=
       ((scheduleRun K (budget n K) xs).blocks.map buildPast).sum+
       ((scheduleRun K (budget n K) xs).blocks.map (buildWindow wins)).sum :=
       fun K=>map_sum_add _ _ _
  simp only [eq,map_sum_add]
  rw [Nat.mul_assoc] at r s ⊢
  omega

#print axioms build_past_bound
#print axioms all_build_past
#print axioms all_build_window
#print axioms entire_shared_rows

def spanWidth (n K : Nat) := min n (nextScale K-1)+1-K

theorem span_width_bound (n K : Nat) (kp : 1≤K) :
    spanWidth n K≤2*K := by
  unfold spanWidth nextScale
  split <;> omega

def actualSegments (n K : Nat) (xs : List SchedUnit) :=
  spanWidth n K*(scheduleRun K (budget n K) xs).blocks.length

theorem actual_segments_total (n : Nat) (xs : List SchedUnit)
    (m : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n) :
    ((scaleList n).map fun K=>actualSegments n K xs).sum≤756*n := by
  have q:=map_sum_mono (scaleList n) (fun K=>actualSegments n K xs)
    (fun K=>scheduledAt n K xs) (fun K mem=>by
      apply Nat.mul_le_mul_right
      exact span_width_bound n K ((scale_props n).1 K mem).1)
  exact Nat.le_trans q (scheduled_total n xs m th)

def queryRows (n : Nat) (wins : List Nat) (b : SchedBlock) :=
  n+32*(b.last-b.first)+intervalMass wins b.first b.last

theorem scale_query_sum (n K : Nat) (xs : List SchedUnit) (wins : List Nat)
    (kp : 1≤K) (kn : K≤n) (len : wins.length=xs.length) :
    ((scheduleRun K (budget n K) xs).blocks.map (queryRows n wins)).sum=
     n*(scheduleRun K (budget n K) xs).blocks.length+32*xs.length+wins.sum := by
  let bs:=(scheduleRun K (budget n K) xs).blocks
  have kb:K≤budget n K := (budget_spec n K kn kp).2.1
  have part:BlockPartition xs.length bs := (schedule_partition kb xs).1
  have sum_const (a : Nat) (xs : List SchedBlock) : (xs.map (fun _=>a)).sum=a*xs.length := by
    induction xs with
    | nil=>simp
    | cons k xs ih=>simp [ih,Nat.mul_add]; omega
  change (bs.map (fun b=>n+32*(b.last-b.first)+intervalMass wins b.first b.last)).sum=_
  rw [map_sum_add,map_sum_add,map_sum_mul,sum_const,(partition_lengths part).1,partition_interval part wins,←len]
  simp [pref,bs]

theorem weighted_all_query (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (m : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (len : wins.length=xs.length) (ulen : xs.length≤n) (hs : wins.sum≤6*n) :
    ((scaleList n).map fun K=>2*K*((scheduleRun K (budget n K) xs).blocks.map (queryRows n wins)).sum).sum≤908*n*n := by
  have eq : ∀ K∈scaleList n,
      2*K*((scheduleRun K (budget n K) xs).blocks.map (queryRows n wins)).sum
      ≤ n*scheduledAt n K xs+76*n*K := by
    intro K mem
    rw [scale_query_sum n K xs wins ((scale_props n).1 K mem).1 ((scale_props n).1 K mem).2 len]
    have mono := Nat.mul_le_mul_left (2*K) (show n*(scheduleRun K (budget n K) xs).blocks.length+32*xs.length+wins.sum ≤ 
      n*(scheduleRun K (budget n K) xs).blocks.length+38*n by omega)
    unfold scheduledAt
    simp only [Nat.mul_add] at mono ⊢
    have e : 2*K*(n*(scheduleRun K (budget n K) xs).blocks.length)=n*(2*K*(scheduleRun K (budget n K) xs).blocks.length) := by ac_rfl
    rw [e] at mono ⊢
    have z : 2*K*(38*n)=76*n*K := by
      calc
        _=(2*38)*(n*K) := by ac_rfl
        _=_ := by simp [Nat.mul_assoc]
    rw [z] at mono
    exact mono
  have e:=map_sum_mono (scaleList n) _ _ eq
  rw [map_sum_add,map_sum_mul,map_sum_mul,List.map_id'] at e
  have seg:=scheduled_total n xs m th
  have a:=Nat.mul_le_mul_left n seg
  have b:=Nat.mul_le_mul_left (76*n) (scale_sum n)
  have a' : n*((scaleList n).map (fun K=>scheduledAt n K xs)).sum≤756*(n*n) := by 
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using a
  have b' : 76*n*(scaleList n).sum≤152*(n*n) := by
    calc
      _≤76*n*(2*n):=b
      _=(76*2)*(n*n):=by ac_rfl
      _=_:=rfl
  rw [Nat.mul_assoc]
  omega

theorem all_query_rows (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (m : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (len : wins.length=xs.length) (ulen : xs.length≤n) (hs : wins.sum≤6*n) :
    ((scaleList n).map fun K=>spanWidth n K*((scheduleRun K (budget n K) xs).blocks.map (queryRows n wins)).sum).sum≤908*n*n := by
  have e:=map_sum_mono (scaleList n) _ (fun K=>2*K*((scheduleRun K (budget n K) xs).blocks.map (queryRows n wins)).sum)
    (fun K mem=>by apply Nat.mul_le_mul_right; exact span_width_bound n K ((scale_props n).1 K mem).1)
  exact Nat.le_trans e (weighted_all_query n xs wins m th len ulen hs)

#print axioms span_width_bound
#print axioms actual_segments_total
#print axioms scale_query_sum
#print axioms weighted_all_query
#print axioms all_query_rows

-- Bounds of the literal for-loop for (int v=first; v<=last; ++v).
def askCount (first last : Int) : Nat := (last+1-first).toNat

theorem ask_count_bound (first last : Int) (w : Nat)
    (f : 1≤first) (l : last≤(w : Int)) : askCount first last≤w := by
  unfold askCount
  have h:=Int.toNat_le_toNat (show last+1-first≤(w : Int) by omega)
  simpa using h

structure VirtualAsk where
  i : Nat
  w : Nat
  first : Int
  last : Int
deriving DecidableEq, Repr

def VirtualAsk.count (a : VirtualAsk) := askCount a.first a.last

def virtualBill (j : Nat) (xs : List VirtualAsk) :=
  ((xs.filter (fun a=>decide (a.i%6=j))).map VirtualAsk.count).sum

theorem virtual_partition (xs : List VirtualAsk) :
    virtualBill 0 xs+virtualBill 1 xs+virtualBill 2 xs+
      virtualBill 3 xs+virtualBill 4 xs+virtualBill 5 xs =
      (xs.map VirtualAsk.count).sum := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    unfold virtualBill at *
    have h:=Nat.mod_lt a.i (by decide : 0<6)
    have cases : a.i%6=0 ∨ a.i%6=1 ∨ a.i%6=2 ∨ a.i%6=3 ∨ a.i%6=4 ∨ a.i%6=5 := by omega
    rcases cases with e|e|e|e|e|e <;> simp [e] <;> omega

theorem virtual_bills_bound (xs : List VirtualAsk)
    (good : ∀ a∈xs,1≤a.first ∧ a.last≤(a.w : Int)) :
    virtualBill 0 xs+virtualBill 1 xs+virtualBill 2 xs+
      virtualBill 3 xs+virtualBill 4 xs+virtualBill 5 xs≤(xs.map VirtualAsk.w).sum := by
  rw [virtual_partition]
  exact map_sum_mono xs VirtualAsk.count VirtualAsk.w (fun a m=>ask_count_bound _ _ _ (good a m).1 (good a m).2)

theorem slice_sum (ws : List Nat) (l r : Nat) (h : l≤r) :
    ((ws.take r).drop l).sum=intervalMass ws l r := by
  have e:=List.take_append_drop l (ws.take r)
  rw [List.take_take,Nat.min_eq_left h] at e
  have g:=congrArg List.sum e
  rw [Scan.Phys.sum_append] at g
  unfold intervalMass pref
  omega

theorem interior_window_bound (ws : List Nat) (l r : Nat) (h : l<r) :
    ((ws.take r).drop (l+1)).sum≤intervalMass ws l r := by
  rw [slice_sum _ _ _ (by omega)]
  unfold intervalMass
  have e:=pref_mono ws (show l≤l+1 by omega)
  omega

-- The C++ loop visits i=mod,mod+6,... below R; mod=6 names residue 0.
def modIndices (R m : Nat) := List.range' m ((R+5-m)/6) 6

theorem mod_index_iff (R m i : Nat) (mp : 1≤m) (mh : m≤6) :
    i∈modIndices R m ↔ 1≤i ∧ i<R ∧ i%6=m%6 := by
  rw [modIndices,List.mem_range']
  constructor
  · rintro ⟨j,jh,eq⟩
    omega
  · rintro ⟨ip,ir,e⟩
    have ge : m≤i := by omega
    let j:=(i-m)/6
    have md :(i-m)%6=0 := by omega
    have eq : i=m+6*j := by
      have d:=Nat.mod_add_div (i-m) 6
      dsimp [j]
      omega
    exact ⟨j,by dsimp [j] at eq ⊢; omega,eq⟩

-- Low-debt requests filter at most 32 scans of an interior list.
def lowAsk (indices : List Nat) (p : Nat→Nat→Bool) :=
  ((List.range' 1 32).map fun u=>(indices.filter (fun i=>p i u)).length).sum

theorem low_ask_bound (indices : List Nat) (p : Nat→Nat→Bool) :
    lowAsk indices p≤32*indices.length := by
  unfold lowAsk
  have e:=map_sum_mono (List.range' 1 32) (fun u=>(indices.filter fun i=>p i u).length)
    (fun _=>indices.length) (fun u _=>List.length_filter_le _ _)
  have sum_const (xs : List Nat) : (xs.map (fun _=>indices.length)).sum=xs.length*indices.length := by
    induction xs with
    | nil=>simp
    | cons a xs ih=>simp [ih,Nat.add_mul]; omega
  rw [sum_const,List.length_range'] at e
  exact e

theorem exact_segment_requests (n l r : Nat) (ws : List Nat) (h : l<r)
    (top : Int) (topBound : top≤(n : Int))
    (p : Nat→Nat→Bool) (xs : List VirtualAsk)
    (shape : xs.map VirtualAsk.w=(ws.take r).drop (l+1))
    (good : ∀ a∈xs,1≤a.first ∧ a.last≤(a.w : Int)) :
    top.toNat+lowAsk (List.range' 1 (r-l-1)) p+
      (virtualBill 0 xs+virtualBill 1 xs+virtualBill 2 xs+
      virtualBill 3 xs+virtualBill 4 xs+virtualBill 5 xs)
      ≤ queryRows n ws ⟨l,r,0⟩ := by
  have q:=Int.toNat_le_toNat topBound
  simp at q
  have x:=low_ask_bound (List.range' 1 (r-l-1)) p
  rw [List.length_range'] at x
  have y:=virtual_bills_bound xs good
  rw [shape] at y
  have z:=interior_window_bound ws l r h
  unfold queryRows
  dsimp only
  omega

#print axioms ask_count_bound
#print axioms virtual_partition
#print axioms virtual_bills_bound
#print axioms slice_sum
#print axioms interior_window_bound
#print axioms mod_index_iff
#print axioms low_ask_bound
#print axioms exact_segment_requests

end P2775Temporal.AFBridge