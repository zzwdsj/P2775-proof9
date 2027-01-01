import AFCachedEntry
namespace P2775Temporal.AFBridge
open Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

theorem seed_weight_general (G : Scan.Adj T) {s : Nat} (vs : T.valid s) (ns : s≠T.root) :
    ((afSeeds G s).map (Scan.Phys.weight T s)).sum≤3*T.vertices.length := by
  let xs:=G.kids s
  have h := (all_forks (G.child_list vs) (fun a=>(G.rearScan a).1)
    (fun a=>(G.rearScan a).2) (fun a m=>(G.scanned vs ns a m).1)
    (fun a m=>(G.scanned vs ns a m).2)).2.2
  have ch : ((xs.map Seed.child).map (Scan.Phys.weight T s)).sum=visitsAt T s xs := by
    rw [List.map_map]; rfl
  have pr : ((xs.map Seed.probe).map (Scan.Phys.weight T s)).sum=visitsAt T s xs := by
    rw [List.map_map]; rfl
  rw [afSeeds_eq G vs ns,Adj.seeds,List.map_append,Scan.Phys.sum_append,Adj.deepSeeds,Scan.Phys.deep_weight]
  dsimp only [xs] at *
  split
  · rw [List.map_append,Scan.Phys.sum_append,ch]
    split
    · rw [pr]; omega
    · simp only [List.map_nil,List.sum_nil]; omega
  · simp only [List.map_nil,List.sum_nil]; omega

theorem map_sum_mono (xs : List α) (f g : α→Nat) (h : ∀ x∈xs,f x≤g x) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y m=>h y (by simp [m])))

theorem flat_sum_bound (xs : List α) (f : α→List β) (w : β→Nat) (bound : α→Nat)
    (h : ∀ x∈xs, ((f x).map w).sum≤bound x) :
    ((xs.flatMap f).map w).sum≤(xs.map bound).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_append,Scan.Phys.sum_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y m=>h y (by simp [m])))

theorem shallow_hi_bound (G : Scan.Adj T) (s y : Nat) (A : Holes) :
    ((shallowSpecs G s y A).map BoxSpec.hi).sum≤3*(G.vectors A s y).sizeY := by
  let b:=G.vectors A s y
  let fixed:=decide (T.par s=T.root)
  have length : (shallowSpecs G s y A).length≤3 := by
    unfold shallowSpecs
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have bound := sum_length_bound ((shallowSpecs G s y A).map BoxSpec.hi) b.sizeY
  have q : ∀ z∈(shallowSpecs G s y A).map BoxSpec.hi, z≤b.sizeY := by
    intro z m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    unfold shallowSpecs at mx
    simp only [List.mem_filter,List.mem_cons,List.not_mem_nil,or_false,decide_eq_true_eq] at mx
    obtain ⟨rfl|rfl|rfl,_⟩ := mx
    all_goals
      change _≤(G.vectors A s y).sizeY
      dsimp only
      unfold entryHi
      dsimp only
      repeat' first | omega | split
  rw [List.length_map] at bound
  exact Nat.le_trans (bound q) (Nat.mul_le_mul_right _ length)

theorem deep_hi_bound (G : Scan.Adj T) (A : Holes) (l : List Nat) (u y : Nat) :
    ((deepSpecs G A l u y).map BoxSpec.hi).sum≤(G.vectors A u y).sizeY := by
  unfold deepSpecs
  dsimp only
  split
  · simp [entryHi]; omega
  · simp

theorem all_hi_bound (G : Scan.Adj T) {s : Nat} {A : Holes} (vs : T.valid s) (ns : s≠T.root) :
    ((allBoxSpecs G s A).map BoxSpec.hi).sum≤9*T.vertices.length := by
  let ws:=fun z=>Scan.Phys.weight T s z
  have deep : (((G.cppDeep s).flatMap (fun z=>match z with
      | .deep l u y=>deepSpecs G A l u y
      | _=>[])).map BoxSpec.hi).sum≤((G.cppDeep s).map ws).sum := by
    apply flat_sum_bound
    intro z mz
    obtain ⟨l,u,y,rfl⟩:=cppDeep_only G s z mz
    have m' := mz
    rw [G.cpp_deep vs ns] at m'
    have e := G.deep_sound vs ns m'
    cases e with
    | @deep l u y a r d f cy w eq =>
      have vv := P2775Tree.Walk.valid_vertices w vs
      have vu := vv u (by simp)
      have nu := deep_nonroot d
      have vy := vv y (by simp)
      have my := (G.kid vu nu).mpr ⟨vy,cy⟩
      have size := (G.vector_counts A vu nu my).2.2.1
      change _≤T.vertices.countP (limb T u y)
      rw [←size]
      exact deep_hi_bound G A l u y
  have sh : (((G.kids s).flatMap (fun y=>shallowSpecs G s y A)).map BoxSpec.hi).sum≤
      3*((G.kids s).map (fun y=>ws (.child y))).sum := by
    have e := flat_sum_bound (G.kids s) (fun y=>shallowSpecs G s y A) BoxSpec.hi
      (fun y=>3*ws (.child y)) (fun y m=>by
        have q := (G.vector_counts A vs ns m).2.2.1
        unfold ws
        simp only [Scan.Phys.weight]
        rw [←q]
        exact shallow_hi_bound G s y A)
    have eq : ((G.kids s).map (fun y=>3*ws (.child y)))=
      (((G.kids s).map (fun y=>ws (.child y))).map (fun x=>3*x)) := by rw [List.map_map]; rfl
    rw [eq,sum_scaled] at e
    exact e
  have total := seed_weight_general G vs ns
  change ((afSeeds G s).map ws).sum≤_ at total
  unfold allBoxSpecs afSeeds at *
  rw [List.map_append,Scan.Phys.sum_append] at total ⊢
  let D:=(((G.cppDeep s).flatMap (fun z=>match z with
      | .deep l u y=>deepSpecs G A l u y
      | _=>[])).map BoxSpec.hi).sum
  let Dw:=((G.cppDeep s).map ws).sum
  let S:=(((G.kids s).flatMap (fun y=>shallowSpecs G s y A)).map BoxSpec.hi).sum
  let Sw:=((G.kids s).map (fun y=>ws (.child y))).sum
  change D≤Dw at deep
  change S≤3*Sw at sh
  by_cases big : 2≤(G.kids s).length
  · rw [if_pos big,List.map_append,Scan.Phys.sum_append,List.map_map] at total
    rw [if_pos big]
    change S+D≤9*T.vertices.length
    change Sw+_+Dw≤3*T.vertices.length at total
    omega
  · simp only [big,if_false,List.map_nil,List.sum_nil,Nat.zero_add] at total ⊢
    change D≤9*T.vertices.length
    change Dw≤3*T.vertices.length at total
    omega

#print axioms seed_weight_general
#print axioms shallow_hi_bound
#print axioms deep_hi_bound
#print axioms all_hi_bound
theorem box_inventory_bound (G : Scan.Adj T) {s : Nat} {A : Holes} {x : BoxSpec}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (mx : x∈allBoxSpecs G s A) :
    let w:=x.curve G s A
    w.H+w.fixed.length-w.lo≤T.vertices.length+2 ∧ w.d≤T.vertices.length+2 := by
  intro w
  have good := all_specs_good G vs ns mx
  obtain ⟨par,ok⟩ := good
  change w.ok at ok
  let i:=w.H+w.fixed.length-w.lo
  let z:=w.write 1 i w.lo
  have lp := ok.2.2.1
  have lr := ok.2.2.2.2.1
  have mz : z∈rawBox w := (raw_box_mem w z).mpr ⟨w.lo,1,i,Nat.le_refl _,lr,by omega,lp,Nat.le_refl _,rfl⟩
  have m' := (raw_box_exact G s A x.u x.y x.d x.blocked x.lo x.hi x.walk x.need par ok z).mp mz
  obtain ⟨f,mf,mz'⟩ := List.mem_flatMap.mp m'
  have am := (all_specs_inputs G s A f).mp (List.mem_flatMap.mpr ⟨x,mx,mf⟩)
  have mem : z∈specLongWrites G s A := List.mem_flatMap.mpr ⟨f,am,mz'⟩
  have ez : z=EWrite.mk ⟨w.d+2,i+probeFlag w.need 0,probeFlag w.need 0⟩ (w.price 1 i w.lo) := rfl
  rw [ez] at mem
  have src := (longWrite_exact G vs ns _ _ _ _).mp mem
  have h := source_width G vs ns va ha (Or.inr (Or.inr src))
  have rear : (rearPoints T s A).length≤T.vertices.length := List.filter_sublist.length_le
  unfold entryN at h
  omega

theorem member_sum (xs : List Nat) (x : Nat) (m : x∈xs) : x≤xs.sum := by
  induction xs with
  | nil => simp at m
  | cons a xs ih =>
    rcases List.mem_cons.mp m with rfl|h
    · simp
    · have e:=ih h
      simp; omega

theorem box_size_bound (G : Scan.Adj T) {s : Nat} {A : Holes} {x : BoxSpec}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (mx : x∈allBoxSpecs G s A) :
    let w:=x.curve G s A
    w.H+w.fixed.length+1+w.hi≤20*(T.vertices.length+1) := by
  intro w
  have b := box_inventory_bound G vs ns va ha mx
  change w.H+w.fixed.length-w.lo≤T.vertices.length+2 ∧ _ at b
  have t := all_hi_bound G (A:=A) vs ns
  have q := member_sum _ x.hi (List.mem_map.mpr ⟨x,mx,rfl⟩)
  change w.hi≤_ at q
  have ok := (all_specs_good G vs ns mx).2
  change w.ok at ok
  have h := ok.2.2.2.2.1
  omega

def totalBoxWork (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  ((allBoxSpecs G s A).map (fun x=>boxWork (x.curve G s A))).sum

theorem global_box_work (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    totalBoxWork G s A≤180*T.vertices.length*(T.vertices.length+1) := by
  unfold totalBoxWork
  let n:=T.vertices.length
  have e := map_sum_mono (allBoxSpecs G s A) (fun x=>boxWork (x.curve G s A))
    (fun x=>20*(n+1)*x.hi) (fun x m=>by
      let w:=x.curve G s A
      change boxWork w≤20*(n+1)*w.hi
      have a:=box_work_bound w (all_specs_good G vs ns m).2
      have b:=box_size_bound G vs ns va ha m
      have q:=Nat.mul_le_mul_left w.hi b
      exact Nat.le_trans a (by simpa [n,Nat.mul_comm] using q))
  have eq : ((allBoxSpecs G s A).map (fun x=>20*(n+1)*x.hi))=
    (((allBoxSpecs G s A).map BoxSpec.hi).map (fun a=>20*(n+1)*a)) := by rw [List.map_map]; rfl
  rw [eq,sum_scaled] at e
  have q:=Nat.mul_le_mul_left (20*(n+1)) (all_hi_bound G (A:=A) vs ns)
  exact Nat.le_trans e (by simpa [n,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using q)

theorem global_box_count (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    (buildOnceSelected G s A).length≤180*T.vertices.length*(T.vertices.length+1) := by
  rw [build_once_selected_exact,cached_selected_exact G vs ns]
  unfold carrySelected
  rw [List.length_flatMap]
  let n:=T.vertices.length
  have e := map_sum_mono (allBoxSpecs G s A) (fun x=>(carryBox (x.curve G s A)).length)
    (fun x=>20*(n+1)*x.hi) (fun x m=>by
      let w:=x.curve G s A
      change (carryBox w).length≤20*(n+1)*w.hi
      have a:=carry_box_count w
      have b:=box_size_bound G vs ns va ha m
      change w.H+w.fixed.length+1+w.hi≤20*(n+1) at b
      have l : w.H+w.fixed.length+1≤20*(n+1) := by omega
      have q:=Nat.mul_le_mul_left w.hi l
      exact Nat.le_trans a (by simpa [n,Nat.mul_comm] using q))
  have eq : ((allBoxSpecs G s A).map (fun x=>20*(n+1)*x.hi))=
    (((allBoxSpecs G s A).map BoxSpec.hi).map (fun a=>20*(n+1)*a)) := by rw [List.map_map]; rfl
  rw [eq,sum_scaled] at e
  have q:=Nat.mul_le_mul_left (20*(n+1)) (all_hi_bound G (A:=A) vs ns)
  exact Nat.le_trans e (by simpa [n,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using q)

#print axioms box_inventory_bound
#print axioms box_size_bound
#print axioms global_box_work
#print axioms global_box_count
theorem flat_length_bound (xs : List α) (f : α→List β) (bound : α→Nat)
    (h : ∀ x∈xs,(f x).length≤bound x) :
    (xs.flatMap f).length≤(xs.map bound).sum := by
  rw [List.length_flatMap]
  exact map_sum_mono _ _ _ h

theorem all_input_count (G : Scan.Adj T) {s : Nat} {A : Holes} (vs : T.valid s) (ns : s≠T.root) :
    (actualInputs G s A).length≤3*T.vertices.length := by
  let ws:=fun z=>Scan.Phys.weight T s z
  have deep : ((G.cppDeep s).flatMap (fun z=>match z with
      | .deep l u y=>deepRange G A l u y
      | _=>[])).length≤((G.cppDeep s).map ws).sum := by
    apply flat_length_bound
    intro z mz
    obtain ⟨l,u,y,rfl⟩:=cppDeep_only G s z mz
    have m':=mz
    rw [G.cpp_deep vs ns] at m'
    have e:=G.deep_sound vs ns m'
    cases e with
    | @deep l u y a r d f cy w eq =>
      have vv:=P2775Tree.Walk.valid_vertices w vs
      have vu:=vv u (by simp)
      have nu:=deep_nonroot d
      have vy:=vv y (by simp)
      have my:=(G.kid vu nu).mpr ⟨vy,cy⟩
      have sz:=(G.vector_counts A vu nu my).2.2.1
      change _≤T.vertices.countP (limb T u y)
      rw [←sz]
      exact deep_count G A l u y
  have sh : ((G.kids s).flatMap (fun y=>shallowMerged (G.vectors A s y)
      (decide (T.par s=T.root)) (!A (T.par s)) y)).length≤
      ((G.kids s).map (fun y=>ws (.child y))).sum := by
    apply flat_length_bound
    intro y m
    have q := (G.vector_counts A vs ns m).2.2.1
    unfold ws
    simp only [Scan.Phys.weight]
    rw [←q]
    exact shallow_count _ _ _ _
  have total := seed_weight_general G vs ns
  change ((afSeeds G s).map ws).sum≤_ at total
  unfold actualInputs afSeeds at *
  rw [List.map_append,Scan.Phys.sum_append] at total
  rw [List.length_append]
  let D:=((G.cppDeep s).flatMap (fun z=>match z with
      | .deep l u y=>deepRange G A l u y | _=>[])).length
  let Dw:=((G.cppDeep s).map ws).sum
  let S:=((G.kids s).flatMap (fun y=>shallowMerged (G.vectors A s y)
      (decide (T.par s=T.root)) (!A (T.par s)) y)).length
  let Sw:=((G.kids s).map (fun y=>ws (.child y))).sum
  change D≤Dw at deep
  change S≤Sw at sh
  by_cases big : 2≤(G.kids s).length
  · rw [if_pos big,List.map_append,Scan.Phys.sum_append,List.map_map] at total
    rw [if_pos big]
    change S+D≤3*T.vertices.length
    change Sw+_+Dw≤3*T.vertices.length at total
    omega
  · simp only [big,if_false,List.map_nil,List.sum_nil,List.length_nil,Nat.zero_add] at total ⊢
    change D≤3*T.vertices.length
    change Dw≤3*T.vertices.length at total
    omega

open Pay

theorem short_of_fork_count (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    {f : ForkInput} (mf : f∈actualInputs G s A) (r z : Pay) :
    (shortOfFork G s A f r z).length≤entryN T s A := by
  by_cases h1 : afAllowed G A s f r z
  · by_cases h2 : (afPrepared G A s f).fits (payCounts r z)
    · let v:=afPrepared G A s f
      let i:=(codeImmediate v f.h r z).length
      let q:=probeFlag f.need (payFront r z)
      have src : ShortSource G s A (lockLen f.h r z) (i+q) (payFront r z+q) (codeBase v f.h f.base r z i) :=
        ⟨f,(actual_inputs_iff G vs ns f).mp mf,r,z,i,h1,h2,Nat.le_refl _,rfl,rfl,rfl,rfl⟩
      have cap := short_width G vs ns va ha src
      unfold shortOfFork
      simp only [h1,h2,ite_true,Bool.and_self,if_true,List.length_map,List.length_range]
      change i+1≤entryN T s A
      omega
    · simp [shortOfFork,h1,h2]
  · simp [shortOfFork,h1]

theorem short_fork_count (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    {f : ForkInput} (mf : f∈actualInputs G s A) :
    (allPay.flatMap fun r=>allPay.flatMap fun z=>shortOfFork G s A f r z).length≤25*entryN T s A := by
  have one (r : Pay) : (allPay.flatMap fun z=>shortOfFork G s A f r z).length≤5*entryN T s A := by
    rw [List.length_flatMap]
    have e:=sum_length_bound (allPay.map fun z=>(shortOfFork G s A f r z).length) (entryN T s A)
      (fun x m=>by obtain ⟨z,_,rfl⟩:=List.mem_map.mp m; exact short_of_fork_count G vs ns va ha mf r z)
    simpa [allPay] using e
  rw [List.length_flatMap]
  have e:=sum_length_bound (allPay.map fun r=>(allPay.flatMap fun z=>shortOfFork G s A f r z).length) (5*entryN T s A)
    (fun x m=>by obtain ⟨r,_,rfl⟩:=List.mem_map.mp m; exact one r)
  simp [allPay] at e ⊢
  omega

theorem all_short_count (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    (shortWrites G s A).length≤75*T.vertices.length*(T.vertices.length+3) := by
  unfold shortWrites
  rw [List.length_flatMap]
  have e := sum_length_bound ((actualInputs G s A).map (fun f=>
    (allPay.flatMap fun r=>allPay.flatMap fun z=>shortOfFork G s A f r z).length)) (25*entryN T s A)
    (fun x m=>by obtain ⟨f,mf,rfl⟩:=List.mem_map.mp m; exact short_fork_count G vs ns va ha mf)
  rw [List.length_map] at e
  have rear : (rearPoints T s A).length≤T.vertices.length := List.filter_sublist.length_le
  have width : entryN T s A≤T.vertices.length+3 := by unfold entryN; omega
  have p := Nat.mul_le_mul_left 25 width
  have q := Nat.mul_le_mul (all_input_count G (A:=A) vs ns) p
  exact Nat.le_trans e (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using q)

#print axioms all_input_count
#print axioms short_of_fork_count
#print axioms short_fork_count
#print axioms all_short_count
theorem spec_site (G : Scan.Adj T) {s : Nat} {A : Holes} {x : BoxSpec}
    (vs : T.valid s) (ns : s≠T.root) (m : x∈allBoxSpecs G s A) :
    T.valid x.u ∧ x.u≠T.root ∧ x.y∈G.kids x.u := by
  unfold allBoxSpecs at m
  rcases List.mem_append.mp m with m|m
  · split at m
    · obtain ⟨y,my,mx⟩ := List.mem_flatMap.mp m
      unfold shallowSpecs at mx
      simp only [List.mem_filter,List.mem_cons,List.not_mem_nil,or_false,decide_eq_true_eq] at mx
      obtain ⟨rfl|rfl|rfl,_⟩ := mx <;> exact ⟨vs,ns,my⟩
    · simp at m
  · obtain ⟨z,mz,mx⟩ := List.mem_flatMap.mp m
    obtain ⟨l,u,y,rfl⟩ := cppDeep_only G s z mz
    change x∈deepSpecs G A l u y at mx
    unfold deepSpecs at mx
    dsimp only at mx
    split at mx
    · obtain rfl := List.mem_singleton.mp mx
      rw [G.cpp_deep vs ns] at mz
      have e := G.deep_sound vs ns mz
      cases e with
      | @deep l u y a r d f cy w e =>
        have vv := P2775Tree.Walk.valid_vertices w vs
        have vu:=vv u (by simp)
        have nu:=deep_nonroot d
        have vy:=vv y (by simp)
        exact ⟨vu,nu,(G.kid vu nu).mpr ⟨vy,cy⟩⟩
    · simp at mx

theorem spec_lengths (G : Scan.Adj T) {s : Nat} {A : Holes} {x : BoxSpec}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (m : x∈allBoxSpecs G s A) :
    let w:=x.curve G s A
    w.peer.length≤T.vertices.length ∧ w.arm.length+1≤T.vertices.length ∧
      w.fixed.length≤T.vertices.length+2 ∧ w.d≤T.vertices.length+2 := by
  intro w
  obtain ⟨vu,nu,my⟩ := spec_site G vs ns m
  have vc := (G.vector_counts A vu nu my).2.2
  have ps := peer_size G A x.u x.y
  have as := arm_size G A x.u x.y
  rw [vc.2] at ps
  rw [vc.1] at as
  have p := List.countP_le_length (l:=T.vertices) (p:=siblings T x.u x.y)
  have q := List.countP_le_length (l:=T.vertices) (p:=limb T x.u x.y)
  have b := box_inventory_bound G vs ns va ha m
  have h := (all_specs_good G vs ns m).2
  change w.ok at h
  change w.H+w.fixed.length-w.lo≤T.vertices.length+2 ∧ w.d≤T.vertices.length+2 at b
  have h1 := h.2.2.2.2.1
  have h2 := h.2.2.2.2.2.1
  change w.peer.length≤T.vertices.length ∧ w.arm.length+1≤T.vertices.length ∧
    w.fixed.length≤T.vertices.length+2 ∧ w.d≤T.vertices.length+2
  refine ⟨?_,?_,by omega,b.2⟩
  · change (afPeer G A x.u x.y).length≤T.vertices.length
    omega
  · change (afArm G A x.y).length+1≤T.vertices.length
    omega

theorem signed_depth_bound (G : Scan.Adj T) (A : Holes) (k u d : Nat) :
    ∀ x∈signedCollect G A k u d, x.natAbs≤d+k := by
  induction k generalizing u d with
  | zero => simp [signedCollect]
  | succ k ih =>
    intro x m
    rw [signedCollect,List.mem_cons] at m
    rcases m with rfl|h
    · cases h : A u <;> simp [h] <;> omega
    · obtain ⟨y,my,m⟩ := List.mem_flatMap.mp h
      exact Nat.le_trans (ih y (d+1) x m) (by omega)

theorem signed_side_bound (G : Scan.Adj T) (A : Holes) (u : Nat) :
    ∀ x∈afArm G A u, x.natAbs≤T.vertices.length+1 := by
  intro x h
  unfold afArm at h
  obtain ⟨y,_,m⟩ := List.mem_flatMap.mp ((signedOrder_perm _).mem_iff.mp h)
  have e := signed_depth_bound G A T.vertices.length y 1 x m
  omega

theorem signed_peer_bound (G : Scan.Adj T) (A : Holes) (u y : Nat) :
    ∀ x∈afPeer G A u y, x.natAbs≤T.vertices.length+1 := by
  intro x h
  unfold afPeer at h
  obtain ⟨z,_,m⟩ := List.mem_flatMap.mp ((signedOrder_perm _).mem_iff.mp h)
  have e := signed_depth_bound G A T.vertices.length z 1 x m
  omega

theorem signed_take_bound (xs : List Int) (m N : Nat) (h : ∀ x∈xs,x.natAbs≤N) :
    ∀ x∈(signedTake xs m).2, x≤N := by
  intro x mem
  unfold signedTake at mem
  obtain ⟨z,mz,rfl⟩:=(List.mem_map.mp ((nearest_perm id _).mem_iff.mp mem))
  exact h z (List.mem_of_mem_take mz)

theorem fixed_depth_bound (G : Scan.Adj T) (A : Holes) (s y d : Nat) :
    ∀ x∈afOther G A s y d,x≤T.vertices.length+1 := by
  unfold afOther
  split
  · simp
  · exact signed_take_bound _ _ _ (signed_peer_bound G A s (ascent T y d))

theorem spec_depths (G : Scan.Adj T) (s : Nat) (A : Holes) (x : BoxSpec) :
    let w:=x.curve G s A
    (∀ z∈w.peer,z.natAbs≤T.vertices.length+1) ∧
      (∀ z∈w.arm,z.natAbs≤T.vertices.length+1) ∧
      (∀ z∈w.fixed,z≤T.vertices.length+1) :=
  ⟨signed_peer_bound G A x.u x.y,signed_side_bound G A x.y,fixed_depth_bound G A s x.y x.d⟩

#print axioms spec_site
#print axioms spec_lengths
#print axioms signed_depth_bound
#print axioms signed_side_bound
#print axioms signed_peer_bound
#print axioms signed_take_bound
#print axioms fixed_depth_bound
#print axioms spec_depths
def sortActualWork (xs : List Int) :=
  if xs.length<2 then 1 else countingWork xs (extent xs).1 ((extent xs).2-(extent xs).1+1).toNat

theorem sort_actual_bound (xs : List Int) (N : Nat) (h : ∀ x∈xs,x.natAbs≤N) :
    sortActualWork xs≤3*xs.length+4*N+3 := by
  unfold sortActualWork
  split
  · omega
  · rename_i hn
    have ne : xs≠[] := by intro e; simp [e] at hn
    have q:=actual_sort_work xs N (fun x m=>by have z:=h x m; omega) ne
    omega

def natSortWork (xs : List Nat) := sortActualWork (xs.map Int.ofNat)

theorem nat_sort_bound (xs : List Nat) (N : Nat) (h : ∀ x∈xs,x≤N) :
    natSortWork xs≤3*xs.length+4*N+3 := by
  have e := sort_actual_bound (xs.map Int.ofNat) N (fun x m=>by
    obtain ⟨y,my,rfl⟩:=List.mem_map.mp m
    simpa using h y my)
  simpa [natSortWork] using e

def takeDepthWork (xs : List Int) (m d : Nat) :=
  3*xs.length+1+natSortWork ((xs.take m).map (fun x=>d+x.natAbs))

theorem take_work_bound (xs : List Int) (m d N : Nat) (h : ∀ x∈xs,x.natAbs≤N) :
    takeDepthWork xs m d≤6*xs.length+4*(d+N)+4 := by
  have e := nat_sort_bound ((xs.take m).map (fun x=>d+x.natAbs)) (d+N)
    (fun x mx=>by
      obtain ⟨y,m,rfl⟩:=List.mem_map.mp mx
      have z:=h y (List.mem_of_mem_take m); omega)
  simp only [List.length_map,List.length_take] at e
  unfold takeDepthWork; omega

def prefixArrayWork (xs : List Nat) := natSortWork xs+3*(xs.length+1)

theorem prefix_work_bound (xs : List Nat) (N : Nat) (h : ∀ x∈xs,x≤N) :
    prefixArrayWork xs≤6*xs.length+4*N+6 := by
  have q := nat_sort_bound xs N h
  unfold prefixArrayWork; omega

theorem take_depth_length (xs : List Int) (m d : Nat) : (takeDepth xs m d).2.length≤xs.length := by
  rw [take_depth_exact,List.length_map]
  unfold signedTake ordered
  rw [(nearest_perm id _).length_eq]
  simp; omega

theorem take_depth_values (xs : List Int) (m d N : Nat) (h : ∀ x∈xs,x.natAbs≤N) :
    ∀ x∈(takeDepth xs m d).2,x≤d+N := by
  rw [take_depth_exact]
  intro x m
  obtain ⟨y,my,rfl⟩:=List.mem_map.mp m
  have q := signed_take_bound xs _ _ h y my
  omega

def AYPrepWork (w : CurveBox) (m : Nat) :=
  let p:=takeDepth w.peer (w.H-m) w.d
  let y:=takeDepth w.arm (m-1) (w.d+1)
  let As:=p.2++w.fixed
  let Ys:=(w.d+1)::y.2
  takeDepthWork w.peer (w.H-m) w.d +
    takeDepthWork w.arm (m-1) (w.d+1) + prefixArrayWork As + prefixArrayWork Ys +
      2*(As.length+Ys.length)+20

theorem AY_prep_work (G : Scan.Adj T) {s : Nat} {A : Holes} {x : BoxSpec}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (mx : x∈allBoxSpecs G s A) (m : Nat) :
    AYPrepWork (x.curve G s A) m≤100*(T.vertices.length+1) := by
  let w:=x.curve G s A
  let n:=T.vertices.length
  have ⟨pl,al,fl,dl⟩ := spec_lengths G vs ns va ha mx
  change w.peer.length≤n at pl
  change w.arm.length+1≤n at al
  change w.fixed.length≤n+2 at fl
  change w.d≤n+2 at dl
  have ⟨pd,ad,fd⟩ := spec_depths G s A x
  let p:=takeDepth w.peer (w.H-m) w.d
  let y:=takeDepth w.arm (m-1) (w.d+1)
  have pt := take_work_bound w.peer (w.H-m) w.d (n+1) pd
  have yt := take_work_bound w.arm (m-1) (w.d+1) (n+1) ad
  have pl' : p.2.length≤n := Nat.le_trans (take_depth_length _ _ _) pl
  have yl' : y.2.length≤n := Nat.le_trans (take_depth_length _ _ _) (by omega)
  have pval := take_depth_values w.peer (w.H-m) w.d (n+1) pd
  have yval := take_depth_values w.arm (m-1) (w.d+1) (n+1) ad
  have aw := prefix_work_bound (p.2++w.fixed) (2*n+4) (fun z mz=>by
    rcases List.mem_append.mp mz with m|m
    · have e:=pval z m; omega
    · have e:=fd z m; omega)
  have yw := prefix_work_bound ((w.d+1)::y.2) (2*n+4) (fun z mz=>by
    rcases List.mem_cons.mp mz with rfl|m
    · omega
    · have e:=yval z m; omega)
  simp only [List.length_append,List.length_cons] at aw yw
  change takeDepthWork w.peer (w.H-m) w.d + takeDepthWork w.arm (m-1) (w.d+1)+
      prefixArrayWork (p.2++w.fixed)+prefixArrayWork ((w.d+1)::y.2)+
      2*((p.2++w.fixed).length+((w.d+1)::y.2).length)+20≤100*(n+1)
  simp only [List.length_append,List.length_cons]
  omega

def boxPrepWork (w : CurveBox) :=
  ((intRange w.lo w.hi).map (AYPrepWork w)).sum+2*(w.hi+1)

theorem box_prep_bound (G : Scan.Adj T) {s : Nat} {A : Holes} {x : BoxSpec}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (mx : x∈allBoxSpecs G s A) :
    boxPrepWork (x.curve G s A)≤104*(T.vertices.length+1)*x.hi := by
  let w:=x.curve G s A
  let n:=T.vertices.length
  have h:= (all_specs_good G vs ns mx).2
  change w.ok at h
  have lp := h.2.2.1
  have lh := h.2.2.2.2.1
  have len : (intRange w.lo w.hi).length≤w.hi := by unfold intRange; simp [lh]; omega
  have e := sum_length_bound ((intRange w.lo w.hi).map (AYPrepWork w)) (100*(n+1))
    (fun a ma=>by obtain ⟨m,_,rfl⟩:=List.mem_map.mp ma; exact AY_prep_work G vs ns va ha mx m)
  rw [List.length_map] at e
  have q:=Nat.le_trans e (Nat.mul_le_mul_right _ len)
  have hp : 1≤w.hi := by omega
  change ((intRange w.lo w.hi).map (AYPrepWork w)).sum+2*(w.hi+1)≤104*(n+1)*w.hi
  have t : 2*(w.hi+1)≤4*(n+1)*w.hi := by
    have e:=Nat.mul_le_mul_right w.hi (show 4≤4*(n+1) by omega)
    omega
  rw [show 104*(n+1)*w.hi=100*(n+1)*w.hi+4*(n+1)*w.hi by simp [Nat.add_mul,←Nat.add_mul]]
  exact Nat.add_le_add (by simpa [Nat.mul_comm] using q) t

def totalPrepWork (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  ((allBoxSpecs G s A).map fun x=>boxPrepWork (x.curve G s A)).sum

theorem global_prep_work (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    totalPrepWork G s A≤936*T.vertices.length*(T.vertices.length+1) := by
  unfold totalPrepWork
  let n:=T.vertices.length
  have e:=map_sum_mono (allBoxSpecs G s A) (fun x=>boxPrepWork (x.curve G s A))
    (fun x=>104*(n+1)*x.hi) (fun _ m=>box_prep_bound G vs ns va ha m)
  have eq : ((allBoxSpecs G s A).map (fun x=>104*(n+1)*x.hi))=
    (((allBoxSpecs G s A).map BoxSpec.hi).map (fun a=>104*(n+1)*a)) := by rw [List.map_map]; rfl
  rw [eq,sum_scaled] at e
  have q:=Nat.mul_le_mul_left (104*(n+1)) (all_hi_bound G (A:=A) vs ns)
  exact Nat.le_trans e (by simpa [n,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using q)

#print axioms sort_actual_bound
#print axioms take_work_bound
#print axioms prefix_work_bound
#print axioms AY_prep_work
#print axioms box_prep_bound
#print axioms global_prep_work
theorem fork_prepared_bounds (G : Scan.Adj T) {s : Nat} {A : Holes} {f : ForkInput}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (mf : f∈actualInputs G s A) :
    let n:=T.vertices.length
    let v:=afPrepared G A s f
    f.h≤n+3 ∧ v.G.length≤n ∧ v.S.length≤n+2 ∧ v.Y.length≤n ∧
    (∀ z∈v.G,z≤n+1) ∧ (∀ z∈v.S,z≤n+1) ∧ (∀ z∈v.Y,z≤n+2) := by
  intro n v
  obtain ⟨x,mx,mi⟩ := List.mem_flatMap.mp ((all_specs_inputs G s A f).mpr mf)
  have good:=all_specs_good G vs ns mx
  obtain ⟨par,ok⟩:=good
  let w:=x.curve G s A
  have ⟨pl,al,fl,dl⟩:=spec_lengths G vs ns va ha mx
  have ⟨pd,ad,fd⟩:=spec_depths G s A x
  unfold BoxSpec.inputs boxInputs at mi
  obtain ⟨m,mr,ef⟩ := List.mem_map.mp mi
  have ⟨ml,mh⟩:=mem_intRange.mp mr
  subst f
  have eq := box_prepared G s A x.u x.y x.d x.blocked x.lo x.hi x.walk x.need m par
  change afPrepared G A s _=preparedBins w.peer w.arm w.fixed w.H m at eq
  change x.d+1≤n+3 ∧ v.G.length≤n ∧ v.S.length≤n+2 ∧ v.Y.length≤n ∧
    (∀ z∈v.G,z≤n+1) ∧ (∀ z∈v.S,z≤n+1) ∧ (∀ z∈v.Y,z≤n+2)
  unfold v
  rw [eq]
  change w.d≤n+2 at dl
  change w.peer.length≤n at pl
  change w.arm.length+1≤n at al
  change w.fixed.length≤n+2 at fl
  change w.ok at ok
  have ⟨po,ao,l,lp,lh,eh,ea⟩:=ok
  change w.lo≤m at ml
  change m≤w.hi at mh
  have p:=take_count w.peer (w.H-m) (by omega)
  have a:=take_count w.arm (m-1) (by omega)
  have hh : x.d=w.d := rfl
  unfold preparedBins
  simp only [List.length_cons,List.length_map,p,a]
  refine ⟨by omega,by omega,fl,by omega,?_,fd,?_⟩
  · exact signed_take_bound _ _ _ pd
  · intro z mz
    rcases List.mem_cons.mp mz with rfl|m
    · omega
    · obtain ⟨y,my,rfl⟩:=List.mem_map.mp m
      have h:=signed_take_bound _ _ _ ad y my
      omega

theorem code_immediate_depth (v : Bins) (h n : Nat) (r z : Pay)
    (hh : h≤n+3) (g : ∀ x∈v.G,x≤n+1) (s : ∀ x∈v.S,x≤n+1) (y : ∀ x∈v.Y,x≤n+2) :
    ∀ x∈codeImmediate v h r z,x≤2*n+5 := by
  unfold codeImmediate paidRest Bins.after Bins.shifted immediateReleases
  intro x m
  simp only [List.mem_append] at m
  rcases m with (m|m)|m
  · -- This disjunction is ((G++S)++Y) ++ release.
    rcases m with m|m
    · obtain ⟨a,ma,rfl⟩:=List.mem_map.mp m
      have q:=g a (List.mem_of_mem_drop ma)
      omega
    · have q:=s x (List.mem_of_mem_drop m)
      omega
  · split at m
    · simp at m
    · obtain ⟨a,ma,rfl⟩:=List.mem_map.mp m
      have q:=y a (List.mem_of_mem_drop ma)
      omega
  · split at m
    · simp only [List.mem_range'_1] at m
      split at m <;> omega
    · simp at m

#print axioms fork_prepared_bounds
#print axioms code_immediate_depth
end P2775Temporal.AFBridge