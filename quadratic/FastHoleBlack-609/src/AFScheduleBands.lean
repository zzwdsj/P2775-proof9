import AFScheduleRows
namespace P2775Temporal.AFBridge

def startRecords (n : Nat) (xs : List SchedUnit) :=
  (scaleList n).flatMap fun K=>(scheduleRun K (budget n K) xs).blocks.map fun b=>(b.first,2*K)

def siteCredit (rs : List (Nat×Nat)) (i : Nat) :=
  (rs.map fun (j,c)=>if i=j then c else 0).sum

theorem records_sum (n : Nat) (xs : List SchedUnit) :
    ((startRecords n xs).map Prod.snd).sum=((scaleList n).map fun K=>scheduledAt n K xs).sum := by
  unfold startRecords
  have go (ks : List Nat) : 
      ((ks.flatMap fun K=>(scheduleRun K (budget n K) xs).blocks.map fun b=>(b.first,2*K)).map Prod.snd).sum
        =(ks.map fun K=>scheduledAt n K xs).sum := by
    induction ks with
    | nil=>rfl
    | cons k ks ih=>
      rw [List.flatMap_cons,List.map_append,Scan.Phys.sum_append,ih,List.map_cons,List.sum_cons]
      have same : ((scheduleRun k (budget n k) xs).blocks.map (fun b=>(b.first,2*k))).map Prod.snd=
          (scheduleRun k (budget n k) xs).blocks.map (fun _=>2*k) := by simp [List.map_map,Function.comp_def]
      have sum_const {α : Type} (a : Nat) (zs : List α) :
          (zs.map (fun _=>a)).sum=a*zs.length := by
        induction zs with
        | nil=>simp
        | cons z zs ih=>simp [ih,Nat.mul_add]; omega
      rw [same,sum_const]
      rfl
  exact go _

theorem records_range (n : Nat) (xs : List SchedUnit) :
    ∀ v∈startRecords n xs,v.1<xs.length := by
  intro v m
  obtain ⟨K,km,vm⟩:=List.mem_flatMap.mp m
  obtain ⟨b,bm,rfl⟩:=List.mem_map.mp vm
  have kb:K≤budget n K := (budget_spec n K ((scale_props n).1 K km).2 ((scale_props n).1 K km).1).2.1
  have p:=partition_bounds (schedule_partition kb xs).1 b bm
  exact Nat.lt_of_lt_of_le p.1 p.2

theorem one_credit (n j c : Nat) (h : j<n) :
    ((List.range n).map (fun i=>if i=j then c else 0)).sum=c := by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [List.range_succ,List.map_append,Scan.Phys.sum_append]
    by_cases e : j=n
    · have z : ((List.range n).map (fun i=>if i=j then c else 0)).sum=0 := by
        have ee : (List.range n).map (fun i=>if i=j then c else 0)=(List.range n).map (fun _=>0) := by
          apply List.map_congr_left
          intro i im
          have r:=List.mem_range.mp im
          have ne:i≠j := by omega
          simp [ne]
        rw [ee]
        generalize List.range n=xs
        induction xs with
        | nil=>rfl
        | cons a xs ih=>simp [ih]
      simpa [e] using z
    · have jn:j<n := by omega
      rw [ih jn]
      simp [Ne.symm e]

theorem site_credit_sum (N : Nat) (rs : List (Nat×Nat)) (h : ∀ x∈rs,x.1<N) :
    ((List.range N).map (siteCredit rs)).sum=(rs.map Prod.snd).sum := by
  induction rs with
  | nil=>
    unfold siteCredit
    simp
    generalize List.range N=xs
    induction xs with
    | nil=>rfl
    | cons x xs ih=>simp [ih]
  | cons a rs ih=>
    rcases a with ⟨j,c⟩
    have eq : ∀ i,siteCredit ((j,c)::rs) i=(if i=j then c else 0)+siteCredit rs i := by
      intro i; rfl
    simp only [List.map_cons,List.sum_cons]
    have he : (List.range N).map (siteCredit ((j,c)::rs))=(List.range N).map
        (fun i=>(if i=j then c else 0)+siteCredit rs i) := by
      apply List.map_congr_left; intro i _; exact eq i
    rw [he,map_sum_add,one_credit N j c (h (j,c) (by simp)),ih (fun x m=>h x (by simp [m]))]

theorem start_credit_total (n : Nat) (xs : List SchedUnit)
    (m : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n) :
    ((List.range xs.length).map (siteCredit (startRecords n xs))).sum≤756*n := by
  rw [site_credit_sum _ _ (records_range n xs),records_sum]
  exact scheduled_total n xs m th

theorem map_sum_ge_member {α : Type} (xs : List α) (f : α→Nat) (x : α) (h : x∈xs) :
    f x≤(xs.map f).sum := by
  induction xs with
  | nil=>simp at h
  | cons a xs ih=>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have e:=ih h; omega

theorem start_credit_covers (n : Nat) (xs : List SchedUnit) (K k : Nat)
    (km : K∈scaleList n) (hi : k≤min n (nextScale K-1)) (b : SchedBlock)
    (bm : b∈(scheduleRun K (budget n K) xs).blocks) :
    k≤siteCredit (startRecords n xs) b.first := by
  have m : (b.first,2*K)∈startRecords n xs :=
    List.mem_flatMap.mpr ⟨K,km,List.mem_map.mpr ⟨b,bm,rfl⟩⟩
  have q:=map_sum_ge_member (startRecords n xs)
    (fun (j,c)=>if b.first=j then c else 0) (b.first,2*K) m
  have e : k≤2*K := by unfold nextScale at hi; split at hi <;> omega
  simp at q
  exact Nat.le_trans e q

#print axioms records_sum
#print axioms records_range
#print axioms one_credit
#print axioms site_credit_sum
#print axioms start_credit_total
#print axioms map_sum_ge_member
#print axioms start_credit_covers

open Scan

-- Generic cardinality lemma, not assuming the target enumeration is duplicate-free.
theorem nodup_subset_le {α : Type} [BEq α] [LawfulBEq α] (xs ys : List α)
    (h : xs.Nodup) (sub : ∀ x∈xs,x∈ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil=>simp
  | cons a xs ih=>
    obtain ⟨notmem,nd⟩:=List.nodup_cons.mp h
    have am:=sub a (by simp)
    have ss : ∀ x∈xs,x∈ys.erase a := by
      intro x xm
      have ne:x≠a := by intro e; subst x; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub x (by simp [xm]))
    have q:=ih (ys.erase a) nd ss
    rw [List.length_erase_of_mem am] at q
    cases ys <;> simp_all <;> omega

abbrev SlotTriple := Nat×Nat×Nat

def slotRect (p q : Nat) : List SlotTriple :=
  (List.range (p+1)).flatMap fun k=>
    (List.range (q+1)).flatMap fun b=>
      (List.range 9).map fun z=>(k,b,z)

theorem slot_rect_length (p q : Nat) : (slotRect p q).length=9*(p+1)*(q+1) := by
  unfold slotRect
  rw [List.length_flatMap]
  have eq : ∀ k : Nat, ((List.range (q+1)).flatMap fun b=>(List.range 9).map fun z=>(k,b,z)).length=9*(q+1) := by
    intro k
    rw [List.length_flatMap]
    simp only [List.length_map,List.length_range]
    have sum_const (c : Nat) (xs : List Nat) : (xs.map (fun _=>c)).sum=c*xs.length := by
      induction xs with
      | nil=>simp
      | cons a xs ih=>simp [ih,Nat.mul_add]; omega
    rw [sum_const,List.length_range]
  simp only [eq]
  have sum_const (c : Nat) (xs : List Nat) : (xs.map (fun _=>c)).sum=c*xs.length := by
    induction xs with
    | nil=>simp
    | cons a xs ih=>simp [ih,Nat.mul_add]; omega
  rw [sum_const,List.length_range]
  ac_rfl

theorem slot_rect_member (p q k b z : Nat) (kp : k≤p) (bq : b≤q) (zl : z<9) :
    (k,b,z)∈slotRect p q := by
  unfold slotRect
  exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨z,List.mem_range.mpr zl,rfl⟩⟩⟩

def labelTriple (u : Label) : SlotTriple := ((key u.v).toNat,u.v.b.toNat,(slot u).toNat)

theorem triple_same (u v : Label) (hu : Valid u.v) (hv : Valid v.v)
    (h : labelTriple u=labelTriple v) : CompKey u v := by
  have k1 : 0≤key u.v := by unfold key; obtain ⟨a,l,_⟩:=hu; omega
  have k2 : 0≤key v.v := by unfold key; obtain ⟨a,l,_⟩:=hv; omega
  have b1:=hu.2.2
  have b2:=hv.2.2
  have z1:=(slot_bounds hu).1
  have z2:=(slot_bounds hv).1
  have a:=congrArg Prod.fst h
  have b:=congrArg (fun x=>x.2.1) h
  have c:=congrArg (fun x=>x.2.2) h
  simp [labelTriple] at a b c
  unfold CompKey
  omega

theorem triple_nodup (xs : List Label) (h : DistinctKeys xs)
    (valid : ∀ v∈xs,Valid v.v) : (xs.map labelTriple).Nodup := by
  induction xs with
  | nil=>simp
  | cons u xs ih=>
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp h
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih tail (fun v m=>valid v (by simp [m]))⟩
    intro m
    obtain ⟨v,vm,e⟩:=List.mem_map.mp m
    exact head v vm (triple_same u v (valid u (by simp)) (valid v (by simp [vm])) e.symm)

theorem ordinary_band_slots (n P : Nat) (xs : List Label) (hd : DistinctKeys xs)
    (valid : ∀ v∈xs,Valid v.v)
    (cap : ∀ v∈xs,key v.v≤(n : Int) ∧ v.v.b≤(n : Int))
    (band : ∀ v∈xs,key v.v≤(P : Int) ∨ v.v.b≤(P : Int)) :
    xs.length≤18*(P+1)*(n+1) := by
  have sub : ∀ z∈xs.map labelTriple,z∈slotRect P n++slotRect n P := by
    intro z zm
    obtain ⟨v,vm,rfl⟩:=List.mem_map.mp zm
    have h:=valid v vm
    have b:=cap v vm
    have l:=(slot_bounds h).2
    rw [List.mem_append]
    unfold labelTriple
    rcases band v vm with k|d
    · exact Or.inl (slot_rect_member P n _ _ _ (by omega) (by omega) (by omega))
    · exact Or.inr (slot_rect_member n P _ _ _ (by omega) (by omega) (by omega))
  have e:=nodup_subset_le (xs.map labelTriple) _ (triple_nodup xs hd valid) sub
  rw [List.length_map,List.length_append,slot_rect_length,slot_rect_length] at e
  have eq : 9*(n+1)*(P+1)=9*(P+1)*(n+1) := by ac_rfl
  rw [eq] at e
  rw [show 18*(P+1)*(n+1)=2*(9*(P+1)*(n+1)) by simp [Nat.mul_assoc]; omega]
  omega

#print axioms nodup_subset_le
#print axioms slot_rect_length
#print axioms slot_rect_member
#print axioms triple_same
#print axioms triple_nodup
#print axioms ordinary_band_slots

theorem zip_add_sum (xs ys : List Nat) (h : xs.length=ys.length) :
    (List.zipWith Nat.add xs ys).sum=xs.sum+ys.sum := by
  induction xs generalizing ys with
  | nil=>cases ys <;> simp_all
  | cons x xs ih=>
    cases ys with
    | nil=>simp at h
    | cons y ys=>
      have e:=ih ys (by simp at h; exact h)
      simp only [List.zipWith_cons_cons,List.sum_cons,e]
      change x+y+(xs.sum+ys.sum)=x+xs.sum+(y+ys.sum)
      omega

def siteWidths (n : Nat) (xs : List SchedUnit) (wins : List Nat) :=
  List.zipWith Nat.add (xs.map fun u=>33+u.T)
    (List.zipWith Nat.add wins ((List.range xs.length).map (siteCredit (startRecords n xs))))

theorem width_sum (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (m : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (len : wins.length=xs.length) (ulen : xs.length≤n) (w : wins.sum≤6*n) :
    (siteWidths n xs wins).sum≤883*n ∧ (siteWidths n xs wins).length=xs.length := by
  have h:=start_credit_total n xs m th
  have c : (xs.map fun u=>33+u.T).sum=33*xs.length+(xs.map SchedUnit.T).sum := by
    rw [map_sum_add]
    have e (ys : List SchedUnit) : (ys.map (fun _=>33)).sum=33*ys.length := by
      induction ys with
      | nil=>rfl
      | cons y ys ih=>simp [ih]; omega
    rw [e]
  unfold siteWidths
  constructor
  · rw [zip_add_sum _ _ (by simp [List.length_zipWith,len]),
      zip_add_sum _ _ (by simp [len]),c]
    omega
  · simp [List.length_zipWith,len]

theorem site_width_get (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (len : wins.length=xs.length) (i : Nat) (hi : i<xs.length) :
    (siteWidths n xs wins)[i]'(by simp [siteWidths,List.length_zipWith,len]; exact hi)=
      33+xs[i].T+wins[i]'(by omega)+siteCredit (startRecords n xs) i := by
  simp [siteWidths,List.getElem_zipWith,List.getElem_map,List.getElem_range]
  omega

theorem ordinary_keep_band (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (len : wins.length=xs.length) (i : Nat) (hi : i<xs.length) (k b : Nat)
    (keep : k≤xs[i].T ∨
      (∃ K∈scaleList n, ∃ sb∈(scheduleRun K (budget n K) xs).blocks,
        sb.first=i ∧ k≤min n (nextScale K-1)) ∨ b≤32+wins[i]'(by omega)) :
    k≤(siteWidths n xs wins)[i]'(by simp [siteWidths,List.length_zipWith,len]; exact hi) ∨
    b≤(siteWidths n xs wins)[i]'(by simp [siteWidths,List.length_zipWith,len]; exact hi) := by
  rw [site_width_get n xs wins len i hi]
  rcases keep with h|h|h
  · omega
  · obtain ⟨K,km,sb,bm,eq,hh⟩:=h
    have q:=start_credit_covers n xs K k km hh sb bm
    rw [eq] at q
    omega
  · omega

def statesBound (n : Nat) (P : Nat) (xs : List Label) : Prop :=
  DistinctKeys xs ∧
  (∀ v∈xs,Valid v.v) ∧
  (∀ v∈xs,key v.v≤(n : Int) ∧ v.v.b≤(n : Int)) ∧
  (∀ v∈xs,key v.v≤(P : Int) ∨ v.v.b≤(P : Int))

inductive BandSchedule (n : Nat) : List Nat→List (List Label)→Prop
  | nil : BandSchedule n [] []
  | cons {P : Nat} {f : List Label} {Ps : List Nat} {fs : List (List Label)} :
      statesBound n P f → BandSchedule n Ps fs → BandSchedule n (P::Ps) (f::fs)

theorem ordinary_band_sum (n : Nat) (Ps : List Nat) (fs : List (List Label))
    (h : BandSchedule n Ps fs) :
    (fs.map List.length).sum≤18*(n+1)*(Ps.sum+Ps.length) := by
  induction h with
  | nil=>simp
  | @cons P f Ps fs h rest ih =>
    obtain ⟨hd,hv,hc,hb⟩:=h
    have q:=ordinary_band_slots n P f hd hv hc hb
    have q' : f.length≤18*(n+1)*(P+1) := by
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using q
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [show P+Ps.sum+(Ps.length+1)=P+1+(Ps.sum+Ps.length) by omega,Nat.mul_add]
    omega

theorem entire_ordinary_inputs (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (m : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (len : wins.length=xs.length) (ulen : xs.length≤n) (w : wins.sum≤6*n)
    (fs : List (List Label)) (h : BandSchedule n (siteWidths n xs wins) fs) :
    (fs.map List.length).sum≤15912*n*(n+1) := by
  have q:=ordinary_band_sum n _ fs h
  have e:=width_sum n xs wins m th len ulen w
  have t:=Nat.mul_le_mul_left (18*(n+1))
    (show (siteWidths n xs wins).sum+(siteWidths n xs wins).length≤884*n by omega)
  exact Nat.le_trans q (Nat.le_trans t
    (by rw [show 18*(n+1)*(884*n)=15912*n*(n+1) by
      calc
        _=(18*884)*(n*(n+1)) := by ac_rfl
        _=_:=by simp [Nat.mul_assoc]]; exact Nat.le_refl _))

#print axioms zip_add_sum
#print axioms width_sum
#print axioms site_width_get
#print axioms ordinary_keep_band
#print axioms ordinary_band_sum
#print axioms entire_ordinary_inputs

def fixedRect (n k : Nat) : List SlotTriple :=
  (List.range (n+1)).flatMap fun b=>(List.range 9).map fun z=>(k,b,z)

theorem fixed_rect_length (n k : Nat) : (fixedRect n k).length=9*(n+1) := by
  unfold fixedRect
  rw [List.length_flatMap]
  simp only [List.length_map,List.length_range]
  have sum_const (xs : List Nat) : (xs.map (fun _=>9)).sum=9*xs.length := by
    induction xs with
    | nil=>rfl
    | cons a xs ih=>simp [ih]; omega
  rw [sum_const,List.length_range]

theorem fixed_inventory_slots (n k : Nat) (xs : List Label) (hd : DistinctKeys xs)
    (valid : ∀ v∈xs,Valid v.v)
    (cap : ∀ v∈xs,key v.v=(k : Int) ∧ v.v.b≤(n : Int)) :
    xs.length≤9*(n+1) := by
  have sub : ∀ z∈xs.map labelTriple,z∈fixedRect n k := by
    intro z zm
    obtain ⟨v,vm,rfl⟩:=List.mem_map.mp zm
    have h:=valid v vm
    have b:=cap v vm
    have l:=(slot_bounds h).2
    unfold labelTriple fixedRect
    rw [b.1]
    simp only [Int.toNat_ofNat]
    exact List.mem_flatMap.mpr ⟨v.v.b.toNat,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨(slot v).toNat,List.mem_range.mpr (by omega),rfl⟩⟩
  have e:=nodup_subset_le (xs.map labelTriple) _ (triple_nodup xs hd valid) sub
  rwa [List.length_map,fixed_rect_length] at e

-- One exact literal selectRows invocation for each boundary, low-debt and
-- modulo class; empty requests can only decrease the work.
structure SegmentCalls where
  rows : List Nat
  columns : Nat
deriving DecidableEq, Repr

def SegmentCalls.columnWork (s : SegmentCalls) := s.rows.length*s.columns
def SegmentCalls.rowWork (s : SegmentCalls) := s.rows.sum

theorem segment_columns (n : Nat) (xs : List SegmentCalls)
    (count : xs.length≤756*n)
    (loc : ∀ s∈xs,s.rows.length≤39 ∧ s.columns≤9*(n+1)) :
    (xs.map SegmentCalls.columnWork).sum≤265356*n*(n+1) := by
  have q:=map_sum_mono xs SegmentCalls.columnWork (fun _=>39*(9*(n+1)))
    (fun s m=>Nat.mul_le_mul (loc s m).1 (loc s m).2)
  have sum_const (a : Nat) (xs : List SegmentCalls) : (xs.map (fun _=>a)).sum=a*xs.length := by
    induction xs with
    | nil=>simp
    | cons x xs ih=>simp [ih,Nat.mul_add]; omega
  rw [sum_const] at q
  have e:=Nat.mul_le_mul_left (39*(9*(n+1))) count
  exact Nat.le_trans q (Nat.le_trans e (by
    rw [show 39*(9*(n+1))*(756*n)=265356*n*(n+1) by
      calc
        _=(39*9*756)*(n*(n+1)) := by ac_rfl
        _=_ := by simp [Nat.mul_assoc]]
    exact Nat.le_refl _))

theorem segment_all_select_work (n : Nat) (xs : List SegmentCalls)
    (count : xs.length≤756*n)
    (row : (xs.map SegmentCalls.rowWork).sum≤908*n*n)
    (loc : ∀ s∈xs,s.rows.length≤39 ∧ s.columns≤9*(n+1)) :
    (xs.map fun s=>s.columnWork+s.rowWork).sum≤266264*n*(n+1) := by
  have c:=segment_columns n xs count loc
  rw [map_sum_add]
  have r:=Nat.mul_le_mul_left (908*n) (show n≤n+1 by omega)
  have cr : 908*n*n≤908*(n*(n+1)) := by
    rw [←Nat.mul_assoc]
    exact r
  rw [Nat.mul_assoc] at c ⊢
  omega

theorem segment_output_bound (n : Nat) (xs : List SegmentCalls)
    (row : (xs.map SegmentCalls.rowWork).sum≤908*n*n) :
    (xs.map fun s=>16*s.rowWork).sum≤14528*n*n := by
  rw [map_sum_mul]
  have e := Nat.mul_le_mul_left 16 row
  rw [Nat.mul_assoc] at e ⊢
  omega

#print axioms fixed_rect_length
#print axioms fixed_inventory_slots
#print axioms segment_columns
#print axioms segment_all_select_work
#print axioms segment_output_bound

end P2775Temporal.AFBridge