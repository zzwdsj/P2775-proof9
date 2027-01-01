import AFEntryWork
namespace P2775Temporal.AFBridge
open Scan Pay
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

theorem code_base_split (v : Bins) (h base : Nat) (r z : Pay) (i : Nat) :
    codeBase v h base r z i=codeBase v h base r z 0+bill (codeImmediate v h r z) i+i := by
  unfold codeBase
  simp [bill,weight]
  omega

def shortOfForkFast (G : Scan.Adj T) (s : Nat) (A : Holes) (f : ForkInput) (r z : Pay) : List EWrite :=
  let v:=afPrepared G A s f
  let q:=probeFlag f.need (payFront r z)
  if @ite _ (afAllowed G A s f r z) (decideAllowed G A s f r z) true false &&
    @ite _ (v.fits (payCounts r z)) (decideFits v (payCounts r z)) true false
  then
    let xs := codeImmediate v f.h r z
    let pf := prefixArray xs 0
    let fee0 := codeBase v f.h f.base r z 0
    (pf.toList.zipIdx).map fun (c,i)=>
      ⟨⟨lockLen f.h r z,i+q,payFront r z+q+3⟩,fee0+c+i⟩
  else []

theorem short_fast_exact (G : Scan.Adj T) (s : Nat) (A : Holes) (f : ForkInput) (r z : Pay) (w : EWrite) :
    w∈shortOfForkFast G s A f r z↔w∈shortOfFork G s A f r z := by
  unfold shortOfForkFast shortOfFork
  dsimp only
  by_cases h1 : afAllowed G A s f r z
  · by_cases h2 : (afPrepared G A s f).fits (payCounts r z)
    · simp only [h1,h2,ite_true,Bool.and_self,if_true,List.mem_map,List.mem_range]
      constructor
      · rintro ⟨⟨p,i⟩,m,rfl⟩
        have e := zip_member.mp m
        rw [Array.getElem?_toList] at e
        have cap : i≤(codeImmediate (afPrepared G A s f) f.h r z).length := by
          have q := List.getElem?_eq_some_iff.mp (zip_member.mp m)
          have a:=q.1
          rw [Array.length_toList,prefix_array_size] at a
          omega
        rw [prefix_array_exact _ _ _ cap] at e
        simp at e
        refine ⟨i,by omega,?_⟩
        rw [←e,code_base_split]
      · rintro ⟨i,m,rfl⟩
        have h := prefix_array_exact (codeImmediate (afPrepared G A s f) f.h r z) 0 i (by omega)
        simp only [Nat.zero_add] at h
        refine ⟨(bill (codeImmediate (afPrepared G A s f) f.h r z) i,i),?_,?_⟩
        · exact zip_member.mpr (by rwa [Array.getElem?_toList])
        · rw [code_base_split (afPrepared G A s f) f.h f.base r z i]
    · simp [h1,h2]
  · simp [h1]

def shortWritesFast (G : Scan.Adj T) (s : Nat) (A : Holes) : List EWrite :=
  (actualInputs G s A).flatMap fun f=>
    allPay.flatMap fun r=>allPay.flatMap fun z=>shortOfForkFast G s A f r z

theorem short_writes_fast_exact (G : Scan.Adj T) (s : Nat) (A : Holes) (w : EWrite) :
    w∈shortWritesFast G s A ↔ w∈shortWrites G s A := by
  simp [shortWritesFast,shortWrites,short_fast_exact]

def directWritesFast (G : Scan.Adj T) (s : Nat) (A : Holes) : List EWrite :=
  ((prefixArray (G.sideDepths A s++[0]) 0).toList.zipIdx).map fun (c,i)=>⟨⟨i,0,0⟩,c+i⟩

theorem direct_fast_exact (G : Scan.Adj T) {s : Nat} {A : Holes} (vs : T.valid s) (ns : s≠T.root)
    (ha : A s=true) (w : EWrite) :
    w∈directWritesFast G s A↔w∈directWrites T s A := by
  have perm := G.base_perm vs ns ha
  have len : (G.sideDepths A s++[0]).length=(rearPoints T s A).length := by
    rw [perm.length_eq,List.length_map]
  have eq (i : Nat) : bill (G.sideDepths A s++[0]) i=
      bill ((rearPoints T s A).map (T.cutTree.distance s)) i := by
    unfold bill
    rw [show nearest id _=nearest id _ from ordered_perm perm]
  unfold directWritesFast directWrites
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨⟨c,i⟩,m,rfl⟩
    have p := zip_member.mp m
    have cap : i≤(G.sideDepths A s++[0]).length := by
      have a:=(List.getElem?_eq_some_iff.mp p).1
      rw [Array.length_toList,prefix_array_size] at a
      omega
    rw [Array.getElem?_toList,prefix_array_exact _ _ _ cap,Nat.zero_add,eq] at p
    simp at p
    refine ⟨i,by omega,?_⟩
    unfold DirectCodePrice
    rw [p,Int.natCast_add]
  · rintro ⟨i,m,rfl⟩
    have cap : i≤(G.sideDepths A s++[0]).length := by omega
    have p := prefix_array_exact (G.sideDepths A s++[0]) 0 i cap
    rw [Nat.zero_add,eq] at p
    refine ⟨(bill ((rearPoints T s A).map (T.cutTree.distance s)) i,i),?_,?_⟩
    · exact zip_member.mpr (by rwa [Array.getElem?_toList])
    · unfold DirectCodePrice
      simp

def fastAllWrites (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  directWritesFast G s A++shortWritesFast G s A++buildOnceSelected G s A

theorem all_fast_cover (G : Scan.Adj T) {s : Nat} {A : Holes} (vs : T.valid s) (ns : s≠T.root)
    (ha : A s=true) : WriteCover (fastAllWrites G s A) (baseWrites G s A) := by
  have c := cover_append (directWrites T s A++shortWrites G s A)
    (carry_selected_cover G (A:=A) vs ns)
  intro k B
  unfold fastAllWrites baseWrites
  rw [build_once_selected_exact,cached_selected_exact G vs ns]
  simp only [List.mem_append,direct_fast_exact G vs ns ha,short_writes_fast_exact] at c ⊢
  simpa only [List.mem_append] using c k B

def wholeFastE (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  finishGrid (applyWrites (newGrid (entryN T s A)) (fastAllWrites G s A)) (entryN T s A)

def wholeFastLabels (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  readLabels (wholeFastE G s A) (entryN T s A) ((rows T s A).map targets).sum ((rows T s A).map holes).sum

theorem whole_fast_label_exact (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (ha : A s=true) (v : Label) :
    v∈wholeFastLabels G s A↔v∈entranceLabels G s A := by
  have eq (a l b : Nat) (c : Int) :
      Label.mk ⟨a,l,b⟩ c∈wholeFastLabels G s A↔Label.mk ⟨a,l,b⟩ c∈entranceLabels G s A := by
    unfold wholeFastLabels entranceLabels wholeFastE completedE baseGrid
    rw [read_label_exact,read_label_exact]
    constructor
    · rintro ⟨cap,tk,hb,bh,e⟩
      have kv : keyValid (entryN T s A) ⟨l,a,b⟩ := by unfold keyValid; dsimp; omega
      rw [cover_finish _ (all_fast_cover G vs ns ha) _ kv hb] at e
      exact ⟨cap,tk,hb,bh,e⟩
    · rintro ⟨cap,tk,hb,bh,e⟩
      have kv : keyValid (entryN T s A) ⟨l,a,b⟩ := by unfold keyValid; dsimp; omega
      rw [cover_finish _ (all_fast_cover G vs ns ha) _ kv hb]
      exact ⟨cap,tk,hb,bh,e⟩
  constructor
  · intro m
    obtain ⟨a,l,b,e⟩ := emitted_nat _ _ _ _ m
    have ev : v=Label.mk ⟨a,l,b⟩ v.c := by cases v; simp_all
    rw [ev] at m ⊢
    exact (eq a l b _).mp m
  · intro m
    obtain ⟨a,l,b,e⟩ := emitted_nat _ _ _ _ m
    have ev : v=Label.mk ⟨a,l,b⟩ v.c := by cases v; simp_all
    rw [ev] at m ⊢
    exact (eq a l b _).mpr m

theorem solves_whole_fast_entry (G : Scan.Adj T) {W : World}
    (vs : T.valid W.robot) (ns : W.robot≠T.root) (va : ValidHoles T.cutTree W.holes)
    (ha : W.holes W.robot=true) (B : Nat) :
    SolvesWithin T W B ↔
      ∃ v∈wholeFastLabels G W.robot W.holes, ∃ n,
        GreedyRun v.v (Scan.rows T W.robot W.holes) n ∧ v.c+n+T.dep W.robot≤(B:Int) := by
  rw [e_list_budget_iff G vs ns va ha B]
  unfold EListBudget
  simp [whole_fast_label_exact G vs ns ha]

#print axioms code_base_split
#print axioms short_fast_exact
#print axioms short_writes_fast_exact
#print axioms direct_fast_exact
#print axioms all_fast_cover
#print axioms whole_fast_label_exact
#print axioms solves_whole_fast_entry
def shortPayWork (G : Scan.Adj T) (s : Nat) (A : Holes) (f : ForkInput) (r z : Pay) : Nat :=
  let v:=afPrepared G A s f
  let scan:=4*(v.G.length+v.S.length+v.Y.length)+20
  if @ite _ (afAllowed G A s f r z) (decideAllowed G A s f r z) true false &&
    @ite _ (v.fits (payCounts r z)) (decideFits v (payCounts r z)) true false
  then
    let xs:=codeImmediate v f.h r z
    scan+prefixArrayWork xs+2*(xs.length+1)
  else scan

theorem short_pay_work_bound (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    {f : ForkInput} (mf : f∈actualInputs G s A) (r z : Pay) :
    shortPayWork G s A f r z≤100*(T.vertices.length+1) := by
  obtain ⟨hh,gl,sl,yl,gd,sd,yd⟩ := fork_prepared_bounds G vs ns va ha mf
  let v:=afPrepared G A s f
  let n:=T.vertices.length
  unfold shortPayWork
  dsimp only
  by_cases h1 : afAllowed G A s f r z
  · by_cases h2 : v.fits (payCounts r z)
    · change (afPrepared G A s f).fits (payCounts r z) at h2
      simp only [h1,h2,ite_true,Bool.and_self,if_true]
      let i:=(codeImmediate v f.h r z).length
      let q:=probeFlag f.need (payFront r z)
      have src : ShortSource G s A (lockLen f.h r z) (i+q) (payFront r z+q) (codeBase v f.h f.base r z i) :=
        ⟨f,(actual_inputs_iff G vs ns f).mp mf,r,z,i,h1,h2,Nat.le_refl _,rfl,rfl,rfl,rfl⟩
      have cap := short_width G vs ns va ha src
      have rear : (rearPoints T s A).length≤n := List.filter_sublist.length_le
      unfold entryN at cap
      have pw := prefix_work_bound (codeImmediate v f.h r z) (2*n+5) (code_immediate_depth v f.h n r z hh gd sd yd)
      change prefixArrayWork (codeImmediate v f.h r z)≤6*i+4*(2*n+5)+6 at pw
      change v.G.length≤n at gl
      change v.S.length≤n+2 at sl
      change v.Y.length≤n at yl
      change 4*(v.G.length+v.S.length+v.Y.length)+20+
        prefixArrayWork (codeImmediate v f.h r z)+2*(i+1)≤100*(n+1)
      omega
    · have e : ¬(afPrepared G A s f).fits (payCounts r z) := h2
      simp [h1,e]
      omega
  · simp [h1]; omega

def allShortWork (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  ((actualInputs G s A).map fun f=>
    ((allPay.flatMap fun r=>allPay.map fun z=>shortPayWork G s A f r z))).map List.sum |>.sum

theorem all_short_work_bound (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    allShortWork G s A≤7500*T.vertices.length*(T.vertices.length+1) := by
  unfold allShortWork
  let n:=T.vertices.length
  have fbound (f : ForkInput) (mf : f∈actualInputs G s A) :
      (allPay.flatMap fun r=>allPay.map fun z=>shortPayWork G s A f r z).sum≤2500*(n+1) := by
    have e:=sum_length_bound (allPay.flatMap fun r=>allPay.map fun z=>shortPayWork G s A f r z)
      (100*(n+1)) (fun a m=>by
        obtain ⟨r,_,m⟩:=List.mem_flatMap.mp m
        obtain ⟨z,_,rfl⟩:=List.mem_map.mp m
        exact short_pay_work_bound G vs ns va ha mf r z)
    have len : (allPay.flatMap fun r=>allPay.map fun z=>shortPayWork G s A f r z).length=25 := by
      simp [List.length_flatMap,allPay]
    rw [len] at e
    omega
  rw [List.map_map]
  have e:=sum_length_bound ((actualInputs G s A).map (fun f=>(allPay.flatMap fun r=>allPay.map fun z=>shortPayWork G s A f r z).sum))
    (2500*(n+1)) (fun a m=>by obtain ⟨f,mf,rfl⟩:=List.mem_map.mp m; exact fbound f mf)
  rw [List.length_map] at e
  have q:=Nat.mul_le_mul_right (2500*(n+1)) (all_input_count G (A:=A) vs ns)
  exact Nat.le_trans e (by simpa [n,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using q)

theorem direct_prefix_work (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (ha : A s=true) :
    prefixArrayWork (G.sideDepths A s++[0])≤16*(T.vertices.length+1) := by
  have p:=G.base_perm vs ns ha
  have len:=p.length_eq
  rw [List.length_map] at len
  have rr : (rearPoints T s A).length≤T.vertices.length := List.filter_sublist.length_le
  have e:=prefix_work_bound (G.sideDepths A s++[0]) T.vertices.length (fun x m=>by
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp (p.mem_iff.mp m)
    have q:=dist_size T s v
    omega)
  omega

-- A combined counted arithmetic kernel (the array construction, read-out
-- and suffix passes have constant work per cell; tree adjacency DFS enumeration
-- is handled separately by actual-input geometry).
def entranceArithmeticCharge (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  2*totalBoxWork G s A+totalPrepWork G s A+allShortWork G s A+
  prefixArrayWork (G.sideDepths A s++[0])+20*(entryN T s A)*(entryN T s A)

theorem entrance_arithmetic_quadratic (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    entranceArithmeticCharge G s A≤10000*(T.vertices.length+3)*(T.vertices.length+3) := by
  have b:=global_box_work G vs ns va ha
  have p:=global_prep_work G vs ns va ha
  have s' := all_short_work_bound G vs ns va ha
  have d:=direct_prefix_work G vs ns ha
  let n:=T.vertices.length
  have rear : (rearPoints T s A).length≤n := List.filter_sublist.length_le
  have w : entryN T s A≤n+3 := by unfold entryN; omega
  have w2 := Nat.mul_le_mul w w
  have n2 := Nat.mul_le_mul (show n≤n+3 by omega) (show n+1≤n+3 by omega)
  have pos : 1≤n := List.length_pos_of_mem vs
  have dd := Nat.mul_le_mul (show 1≤n+3 by omega) (show n+1≤n+3 by omega)
  change totalBoxWork G s A≤180*n*(n+1) at b
  change totalPrepWork G s A≤936*n*(n+1) at p
  change allShortWork G s A≤7500*n*(n+1) at s'
  change prefixArrayWork (G.sideDepths A s++[0])≤16*(n+1) at d
  unfold entranceArithmeticCharge
  change 2*totalBoxWork G s A+totalPrepWork G s A+allShortWork G s A+
    prefixArrayWork (G.sideDepths A s++[0])+20*(entryN T s A)*(entryN T s A)≤10000*(n+3)*(n+3)
  rw [Nat.mul_assoc 20,Nat.mul_assoc 10000]
  rw [Nat.mul_assoc] at b p s'
  simp only [Nat.one_mul] at dd
  omega

#print axioms short_pay_work_bound
#print axioms all_short_work_bound
#print axioms direct_prefix_work
#print axioms entrance_arithmetic_quadratic
theorem spec_axis (G : Scan.Adj T) {s : Nat} {A : Holes} {x : BoxSpec}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (mx : x∈allBoxSpecs G s A) : Axis T x.y s (x.d+1) := by
  let f:=makeInput (G.vectors A x.u x.y) x.blocked x.need x.y (x.d+1) x.walk x.lo
  have good:=(all_specs_good G vs ns mx).2
  have lr : x.lo≤x.hi := good.2.2.2.2.1
  have mf : f∈x.inputs G A := List.mem_map.mpr ⟨x.lo,mem_intRange.mpr ⟨Nat.le_refl _,lr⟩,rfl⟩
  have am:= (all_specs_inputs G s A f).mp (List.mem_flatMap.mpr ⟨x,mx,mf⟩)
  have ar:=afInput_sound G vs ns ((actual_inputs_iff G vs ns f).mp am)
  obtain ⟨_,_,_,e,_,_,_⟩:=ar.entry vs ns
  exact (e.axis vs ns va ha).1

def otherRaw (G : Scan.Adj T) (s : Nat) (A : Holes) (x : BoxSpec) :=
  if x.d=0 then [] else signedPeer G A s (ascent T x.y x.d)

theorem spec_other_bound (G : Scan.Adj T) {s : Nat} {A : Holes} {x : BoxSpec}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (mx : x∈allBoxSpecs G s A) : (otherRaw G s A x).length≤T.vertices.length := by
  unfold otherRaw
  split
  · simp
  · rename_i ne
    have ax:=spec_axis G vs ns va ha mx
    have m:=G.other_size A ax (by omega)
    have e := afOtherSize_eq G A s x.y x.d
    unfold afOtherSize at e
    rw [if_neg ne,m] at e
    unfold afPeer at e
    rw [(signedOrder_perm _).length_eq] at e
    rw [e]
    unfold branchCount
    exact List.countP_le_length

theorem raw_collect_depth_bound (G : Scan.Adj T) (s : Nat) (A : Holes) (x : BoxSpec) :
    (∀ z∈signedSide G A x.y,z.natAbs≤T.vertices.length+1) ∧
    (∀ z∈signedPeer G A x.u x.y,z.natAbs≤T.vertices.length+1) ∧
    (∀ z∈otherRaw G s A x,z.natAbs≤T.vertices.length+1) := by
  refine ⟨?_,?_,?_⟩
  · intro z m
    exact signed_side_bound G A x.y z ((signedOrder_perm _).mem_iff.mpr m)
  · intro z m
    exact signed_peer_bound G A x.u x.y z ((signedOrder_perm _).mem_iff.mpr m)
  · unfold otherRaw
    split
    · simp
    · intro z m
      exact signed_peer_bound G A s (ascent T x.y x.d) z ((signedOrder_perm _).mem_iff.mpr m)

-- Each signed DFS output is one visited vertex, each recursive child is an
-- edge of a rooted forest, so at most one edge per emitted vertex. The root
-- adjacency check is charged by n. Three such traversals per box (the
-- shallow duplication is at most three and counted in allBoxSpecs).
def collectBoxCharge (G : Scan.Adj T) (s : Nat) (A : Holes) (x : BoxSpec) :=
  let n:=T.vertices.length
  let a:=signedSide G A x.y
  let b:=signedPeer G A x.u x.y
  let c:=otherRaw G s A x
  3*(a.length+b.length+c.length)+3*n+
    sortActualWork a+sortActualWork b+sortActualWork c+10

theorem collect_box_bound (G : Scan.Adj T) {s : Nat} {A : Holes} {x : BoxSpec}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (mx : x∈allBoxSpecs G s A) : collectBoxCharge G s A x≤60*(T.vertices.length+1) := by
  let n:=T.vertices.length
  have ⟨pl,al,fl,dl⟩:=spec_lengths G vs ns va ha mx
  change (afPeer G A x.u x.y).length≤n at pl
  change (afArm G A x.y).length+1≤n at al
  unfold afPeer at pl
  unfold afArm at al
  rw [(signedOrder_perm _).length_eq] at pl al
  have cl:=spec_other_bound G vs ns va ha mx
  have ⟨ad,bd,cd⟩:=raw_collect_depth_bound G s A x
  have a:=sort_actual_bound _ (n+1) ad
  have b:=sort_actual_bound _ (n+1) bd
  have c:=sort_actual_bound _ (n+1) cd
  unfold collectBoxCharge
  dsimp only
  omega

def allCollectCharge (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  ((allBoxSpecs G s A).map (collectBoxCharge G s A)).sum

theorem all_collect_bound (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    allCollectCharge G s A≤540*T.vertices.length*(T.vertices.length+1) := by
  unfold allCollectCharge
  let n:=T.vertices.length
  have e:=map_sum_mono (allBoxSpecs G s A) (collectBoxCharge G s A)
    (fun x=>60*(n+1)*x.hi) (fun x m=>by
      have e:=collect_box_bound G vs ns va ha m
      have h:=(all_specs_good G vs ns m).2.2.2.1
      have i:=(all_specs_good G vs ns m).2.2.2.2.2.1
      change 1≤x.lo at h
      change x.lo≤x.hi at i
      change collectBoxCharge G s A x≤60*(n+1) at e
      exact Nat.le_trans e (Nat.le_trans (by rw [Nat.mul_one]; exact Nat.le_refl _) (Nat.mul_le_mul_left _ (show 1≤x.hi by omega))))
  have eq : ((allBoxSpecs G s A).map (fun x=>60*(n+1)*x.hi))=
    (((allBoxSpecs G s A).map BoxSpec.hi).map (fun a=>60*(n+1)*a)) := by rw [List.map_map]; rfl
  rw [eq,sum_scaled] at e
  have q:=Nat.mul_le_mul_left (60*(n+1)) (all_hi_bound G (A:=A) vs ns)
  exact Nat.le_trans e (by simpa [n,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using q)

#print axioms spec_axis
#print axioms spec_other_bound
#print axioms collect_box_bound
#print axioms all_collect_bound
def entranceFullCharge (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  entranceArithmeticCharge G s A+allCollectCharge G s A+
  4*T.vertices.length*(T.vertices.length+1)

theorem entire_entrance_charge (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    entranceFullCharge G s A≤11000*(T.vertices.length+3)*(T.vertices.length+3) := by
  have a:=entrance_arithmetic_quadratic G vs ns va ha
  have b:=all_collect_bound G vs ns va ha
  let n:=T.vertices.length
  have q:=Nat.mul_le_mul (show n≤n+3 by omega) (show n+1≤n+3 by omega)
  change entranceArithmeticCharge G s A≤10000*(n+3)*(n+3) at a
  change allCollectCharge G s A≤540*n*(n+1) at b
  unfold entranceFullCharge
  change entranceArithmeticCharge G s A+allCollectCharge G s A+4*n*(n+1)≤11000*(n+3)*(n+3)
  rw [Nat.mul_assoc] at a b ⊢
  rw [Nat.mul_assoc 11000]
  omega

def AYCells (w : CurveBox) :=
  ((intRange w.lo w.hi).map fun m=>(pricesAY w m).1.size+(pricesAY w m).2.size).sum

theorem AY_cells_bound (w : CurveBox) (ok : w.ok) :
    AYCells w≤w.hi*(w.H+w.fixed.length+2) := by
  have lp:=ok.2.2.1
  have lh:=ok.2.2.2.2.1
  have eh:=ok.2.2.2.2.2.1
  unfold AYCells
  have e:=sum_length_bound ((intRange w.lo w.hi).map fun m=>(pricesAY w m).1.size+(pricesAY w m).2.size)
    (w.H+w.fixed.length+2) (fun a mm=>by
      obtain ⟨m,mr,rfl⟩:=List.mem_map.mp mm
      obtain ⟨ml,mh⟩:=mem_intRange.mp mr
      have q:=AY_size w ok ml mh
      omega)
  rw [List.length_map] at e
  have len : (intRange w.lo w.hi).length≤w.hi := by unfold intRange; simp [lh]; omega
  exact Nat.le_trans e (Nat.mul_le_mul_right _ len)

def totalAYCells (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  ((allBoxSpecs G s A).map fun x=>AYCells (x.curve G s A)).sum

theorem total_AY_cells_bound (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    totalAYCells G s A≤180*T.vertices.length*(T.vertices.length+1) := by
  unfold totalAYCells
  let n:=T.vertices.length
  have e:=map_sum_mono (allBoxSpecs G s A) (fun x=>AYCells (x.curve G s A))
    (fun x=>20*(n+1)*x.hi) (fun x m=>by
      let w:=x.curve G s A
      change AYCells w≤20*(n+1)*w.hi
      have ok:=(all_specs_good G vs ns m).2
      change w.ok at ok
      have hp:=ok.2.2.1
      have ht:=ok.2.2.2.2.1
      have b:=box_size_bound G vs ns va ha m
      change w.H+w.fixed.length+1+w.hi≤20*(n+1) at b
      have q:=Nat.mul_le_mul_left w.hi (show w.H+w.fixed.length+2≤20*(n+1) by omega)
      exact Nat.le_trans (AY_cells_bound w ok) (by simpa [Nat.mul_comm] using q))
  have eq : ((allBoxSpecs G s A).map (fun x=>20*(n+1)*x.hi))=
    (((allBoxSpecs G s A).map BoxSpec.hi).map (fun a=>20*(n+1)*a)) := by rw [List.map_map]; rfl
  rw [eq,sum_scaled] at e
  have q:=Nat.mul_le_mul_left (20*(n+1)) (all_hi_bound G (A:=A) vs ns)
  exact Nat.le_trans e (by simpa [n,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using q)

#print axioms entire_entrance_charge
#print axioms AY_cells_bound
#print axioms total_AY_cells_bound
end P2775Temporal.AFBridge