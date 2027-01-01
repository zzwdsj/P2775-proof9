import AFGridRun
namespace P2775Temporal.AFBridge
open Scan
open Pay
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

structure CurveBox where
  peer : List Int
  arm : List Int
  fixed : List Nat
  d : Nat
  H : Nat
  start : Nat
  lo : Nat
  hi : Nat
  walk : Nat
  need : Bool

def CurveBox.ok (w : CurveBox) :=
  w.peer.Pairwise (fun a b=>a≤b) ∧ w.arm.Pairwise (fun a b=>a≤b) ∧
  1≤w.lo ∧ w.H-w.lo≤w.peer.length ∧ w.lo≤w.hi ∧
  w.hi≤w.H ∧ w.hi≤w.arm.length+1

def CurveBox.price (w : CurveBox) (v i m : Nat) : Int :=
  entryCurve w.peer w.arm w.fixed w.d w.H w.start v i m+w.walk+
    ((w.d+1)*(w.d+2)/2:Nat)+i+v

def CurveBox.write (w : CurveBox) (v i m : Nat) : EWrite :=
  let q := probeFlag w.need 0
  ⟨⟨w.d+1+v,i+q,q⟩,w.price v i m⟩

def rawBox (w : CurveBox) :=
  (intRange w.lo w.hi).flatMap fun m=>
  (intRange 1 m).flatMap fun v=>
  (List.range (w.H+w.fixed.length-m+1)).map fun i => w.write v i m

def fastBoxRow (w : CurveBox) (v : Nat) :=
  let lo:=max w.lo v
  let upper:=entryUpper w.H w.fixed.length w.hi
  let f:=entryRows w.peer w.arm w.fixed w.d w.H w.start v
  (List.range (w.H+w.fixed.length-lo+1)).map fun i =>
      w.write v i (scanRows f upper lo i)

def fastBox (w : CurveBox) := (intRange 1 w.hi).flatMap (fastBoxRow w)

theorem raw_box_mem (w : CurveBox) (z : EWrite) :
    z∈rawBox w ↔ ∃ m v i, w.lo≤m ∧ m≤w.hi ∧ 1≤v ∧ v≤m ∧
        i≤w.H+w.fixed.length-m ∧ z=w.write v i m := by
  unfold rawBox
  simp only [List.mem_flatMap,mem_intRange,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨m,⟨ml,mh⟩,v,⟨vl,vh⟩,i,ic,e⟩
    exact ⟨m,v,i,ml,mh,vl,vh,by omega,e.symm⟩
  · rintro ⟨m,v,i,ml,mh,vl,vh,ic,e⟩
    exact ⟨m,⟨ml,mh⟩,v,⟨vl,vh⟩,i,by omega,e.symm⟩

theorem fast_box_mem (w : CurveBox) (z : EWrite) :
    z∈fastBox w ↔ ∃ v i, 1≤v ∧ v≤w.hi ∧ i≤w.H+w.fixed.length-max w.lo v ∧
        z=w.write v i (scanRows (entryRows w.peer w.arm w.fixed w.d w.H w.start v)
          (entryUpper w.H w.fixed.length w.hi) (max w.lo v) i) := by
  unfold fastBox fastBoxRow
  simp only [List.mem_flatMap,mem_intRange,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨v,⟨vl,vh⟩,i,ic,e⟩
    exact ⟨v,i,vl,vh,by omega,e.symm⟩
  · rintro ⟨v,i,vl,vh,ic,e⟩
    exact ⟨v,⟨vl,vh⟩,i,by omega,e.symm⟩

theorem curve_box_min (w : CurveBox) (ok : w.ok) (v i : Nat)
    (vp : 1≤v) (vh : v≤w.hi) (ic : i≤w.H+w.fixed.length-max w.lo v) :
    let lo := max w.lo v
    let m := scanRows (entryRows w.peer w.arm w.fixed w.d w.H w.start v)
      (entryUpper w.H w.fixed.length w.hi) lo i
    w.lo≤m ∧ m≤w.hi ∧ v≤m ∧ i≤w.H+w.fixed.length-m ∧
      (∀ x, w.lo≤x→x≤w.hi→v≤x→i≤w.H+w.fixed.length-x→w.price v i m≤w.price v i x) ∧
      scanCost (entryRows w.peer w.arm w.fixed w.d w.H w.start v)
       (entryUpper w.H w.fixed.length w.hi) lo i+m=i+1+w.hi := by
  obtain ⟨po,ao,l,lp,lh,eh,ea⟩ := ok
  intro lo m
  have e := curve_scan_exact w.peer w.arm w.fixed w.d w.H w.start v lo w.hi po ao
    (by dsimp [lo]; omega) (by dsimp [lo]; omega)
    (by dsimp [lo]; omega) (by dsimp [lo]; omega) eh ea i ic
  change IsLeftMin _ lo (entryUpper w.H w.fixed.length w.hi i) m ∧
    scanCost _ _ lo i+m=i+1+entryUpper w.H w.fixed.length w.hi 0 at e
  obtain ⟨⟨ml,mh,minimum,_⟩,cost⟩ := e
  have xh := mh
  change m≤min w.hi (w.H+w.fixed.length-i) at xh
  have h0 : entryUpper w.H w.fixed.length w.hi 0=w.hi := by unfold entryUpper; omega
  rw [h0] at cost
  have hlo : w.lo≤m := by dsimp [lo] at ml; omega
  have hv : v≤m := by dsimp [lo] at ml; omega
  refine ⟨hlo,by omega,hv,by omega,?_,cost⟩
  intro x xl xh' xv xi
  have xm : lo≤x := by dsimp [lo]; omega
  have xx : x≤entryUpper w.H w.fixed.length w.hi i := by unfold entryUpper; omega
  have le := minimum x xm xx
  unfold CurveBox.price
  unfold entryRows at le
  omega

theorem fast_box_cover (w : CurveBox) (ok : w.ok) : WriteCover (fastBox w) (rawBox w) := by
  intro k B
  constructor
  · rintro ⟨z,mem,ek,le⟩
    obtain ⟨v,i,vp,vh,ic,e⟩ := (fast_box_mem w z).mp mem
    let m:=scanRows (entryRows w.peer w.arm w.fixed w.d w.H w.start v)
      (entryUpper w.H w.fixed.length w.hi) (max w.lo v) i
    have mn := curve_box_min w ok v i vp vh ic
    change w.lo≤m ∧ m≤w.hi ∧ v≤m ∧ i≤w.H+w.fixed.length-m ∧ _ at mn
    exact ⟨z,(raw_box_mem w z).mpr ⟨m,v,i,mn.1,mn.2.1,vp,mn.2.2.1,mn.2.2.2.1,e⟩,ek,le⟩
  · rintro ⟨z,mem,ek,le⟩
    obtain ⟨m,v,i,ml,mh,vp,vm,ic,e⟩ := (raw_box_mem w z).mp mem
    have vh : v≤w.hi := by omega
    have ic' : i≤w.H+w.fixed.length-max w.lo v := by omega
    let m':=scanRows (entryRows w.peer w.arm w.fixed w.d w.H w.start v)
      (entryUpper w.H w.fixed.length w.hi) (max w.lo v) i
    have mn := curve_box_min w ok v i vp vh ic'
    change w.lo≤m' ∧ m'≤w.hi ∧ v≤m' ∧ i≤w.H+w.fixed.length-m' ∧
      (∀ x, w.lo≤x→x≤w.hi→v≤x→i≤w.H+w.fixed.length-x→w.price v i m'≤w.price v i x) ∧ _ at mn
    have hle := mn.2.2.2.2.1 m ml mh vm ic
    refine ⟨w.write v i m',(fast_box_mem w _).mpr ⟨v,i,vp,vh,ic',rfl⟩,?_,?_⟩
    · rw [e] at ek
      exact ek
    · rw [e] at le
      change w.price v i m≤B at le
      exact Int.le_trans hle le

#print axioms raw_box_mem
#print axioms fast_box_mem
#print axioms curve_box_min
#print axioms fast_box_cover
theorem take_count (xs : List Int) (m : Nat) (h : m≤xs.length) :
    (signedTake xs m).2.length=m := by
  unfold signedTake ordered
  rw [(nearest_perm id _).length_eq]
  simp [Nat.min_eq_left h]

theorem immediate_count (w : CurveBox) (m : Nat)
    (h : 1≤m) (mh : m≤w.H) (p : w.H-m≤w.peer.length) (a : m-1≤w.arm.length) :
    (codeImmediate (preparedBins w.peer w.arm w.fixed w.H m) (w.d+1) NONE NONE).length=
      w.H+w.fixed.length-m := by
  have p' := take_count w.peer (w.H-m) p
  have a' := take_count w.arm (m-1) a
  simp [codeImmediate,preparedBins,paidRest,Bins.after,Bins.shifted,payCounts,Pay.hit,immediateReleases,p']
  omega

theorem locked_count (w : CurveBox) (m : Nat)
    (h : 1≤m) (a : m-1≤w.arm.length) :
    (codeLockedTail (preparedBins w.peer w.arm w.fixed w.H m) (w.d+1) NONE NONE).length=m := by
  have a' := take_count w.arm (m-1) a
  simp [codeLockedTail,preparedBins,paidRest,Bins.after,Bins.shifted,payCounts,Pay.hit,a']
  omega

def makeBox (G : Scan.Adj T) (s : Nat) (A : Holes)
    (u y d blocked lo hi walk : Nat) (need : Bool) : CurveBox :=
  let b := G.vectors A u y
  ⟨afPeer G A u y,afArm G A y,afOther G A s y d,d,b.y0+b.gf.length-blocked,b.y0,lo,hi,walk,need⟩

theorem peer_size (G : Scan.Adj T) (A : Holes) (u y : Nat) :
    (afPeer G A u y).length=(G.vectors A u y).sizeG := by
  unfold afPeer
  rw [signed_peer_eq]
  simp [signedDepth,Adj.vectors,Vectors.sizeG]

theorem arm_size (G : Scan.Adj T) (A : Holes) (u y : Nat) :
    (afArm G A y).length+1=(G.vectors A u y).sizeY := by
  unfold afArm
  rw [signed_side_eq]
  simp [signedDepth,Adj.vectors,Vectors.sizeY]

theorem make_box_ok (G : Scan.Adj T) (s : Nat) (A : Holes)
    (u y d blocked lo hi walk : Nat) (need fixed : Bool)
    (ml : entryLo (G.vectors A u y) blocked fixed≤lo)
    (mh : hi≤entryHi (G.vectors A u y) blocked fixed) (lr : lo≤hi) :
    (makeBox G s A u y d blocked lo hi walk need).ok := by
  have range := (mem_entryRange (G.vectors A u y) blocked fixed lo).mp
    (mem_intRange.mpr ⟨ml,by omega⟩)
  have range' := (mem_entryRange (G.vectors A u y) blocked fixed hi).mp
    (mem_intRange.mpr ⟨by omega,mh⟩)
  unfold CurveBox.ok makeBox
  dsimp only
  rw [peer_size,arm_size G A u y]
  refine ⟨signedOrder_sorted _,signedOrder_sorted _,range.1,?_,lr,?_,range'.2.1⟩
  all_goals omega

theorem box_prepared (G : Scan.Adj T) (s : Nat) (A : Holes)
    (u y d blocked lo hi walk : Nat) (need : Bool) (m : Nat)
    (par : ascent T y 1=u) :
    afPrepared G A s (makeInput (G.vectors A u y) blocked need y (d+1) walk m)=
      preparedBins (makeBox G s A u y d blocked lo hi walk need).peer
        (makeBox G s A u y d blocked lo hi walk need).arm
        (makeBox G s A u y d blocked lo hi walk need).fixed
        (makeBox G s A u y d blocked lo hi walk need).H m := by
  simp [afPrepared,makeInput,par,makeBox,preparedBins]

theorem box_base (G : Scan.Adj T) (s : Nat) (A : Holes)
    (u y d blocked lo hi walk : Nat) (need : Bool) (m : Nat) :
    let w := makeBox G s A u y d blocked lo hi walk need
    (makeInput (G.vectors A u y) blocked need y (d+1) walk m).base=
      (signedTake w.peer (w.H-m)).1+(signedTake w.arm (m-1)).1+((m:Int)-w.start).natAbs+walk := by
  intro w
  unfold w makeBox
  simp only [makeInput,afPeer,afArm,signed_take_peer,signed_take_side,Vectors.adjust,Adj.vectors]
  omega

theorem box_price (w : CurveBox) (ok : w.ok) (m v i : Nat)
    (ml : w.lo≤m) (mh : m≤w.hi) (vp : 1≤v) (vm : v≤m) (ic : i≤w.H+w.fixed.length-m) :
    w.price v i m=
    codeBase (preparedBins w.peer w.arm w.fixed w.H m) (w.d+1)
      ((signedTake w.peer (w.H-m)).1+(signedTake w.arm (m-1)).1+((m:Int)-w.start).natAbs+w.walk)
      NONE NONE i+
      ((w.d+1)*(w.d+2)/2:Nat)+v+
      bill (codeLockedTail (preparedBins w.peer w.arm w.fixed w.H m) (w.d+1) NONE NONE) v := by
  obtain ⟨po,ao,l,lp,lh,eh,ea⟩ := ok
  have e := curve_matches_long w.peer w.arm w.fixed w.d w.H w.start v i m w.walk
    (by omega) (by omega) (by omega) (by omega) (by omega) vm vp
  dsimp only at e
  unfold CurveBox.price
  rw [←e,codeLockFee]
  simp [lockLen,show ¬w.d+1+v≤w.d+1 by omega,show w.d+1+v-(w.d+1)=v by omega,
    show w.d+1+1=w.d+2 by omega]
  omega

#print axioms take_count
#print axioms immediate_count
#print axioms locked_count
#print axioms make_box_ok
#print axioms box_prepared
#print axioms box_base
#print axioms box_price
def boxInputs (G : Scan.Adj T) (A : Holes)
    (u y d blocked lo hi walk : Nat) (need : Bool) : List ForkInput :=
  (intRange lo hi).map (makeInput (G.vectors A u y) blocked need y (d+1) walk)

theorem raw_box_exact (G : Scan.Adj T) (s : Nat) (A : Holes)
    (u y d blocked lo hi walk : Nat) (need : Bool)
    (par : ascent T y 1=u)
    (ok : (makeBox G s A u y d blocked lo hi walk need).ok) (z : EWrite) :
    z∈rawBox (makeBox G s A u y d blocked lo hi walk need) ↔
      z∈(boxInputs G A u y d blocked lo hi walk need).flatMap (longOfFork G s A) := by
  let w := makeBox G s A u y d blocked lo hi walk need
  change z∈rawBox w↔_
  have bounds (m : Nat) (ml : lo≤m) (mh : m≤hi) :
      1≤m ∧ m≤w.H ∧ w.H-m≤w.peer.length ∧ m-1≤w.arm.length := by
    obtain ⟨po,ao,l,lp,lh,eh,ea⟩ := ok
    change 1≤lo at l
    change w.H-lo≤w.peer.length at lp
    change hi≤w.H at eh
    change hi≤w.arm.length+1 at ea
    omega
  have equivalence (m : Nat) (ml : lo≤m) (mh : m≤hi) :
      let f := makeInput (G.vectors A u y) blocked need y (d+1) walk m
      z∈longOfFork G s A f↔ ∃ v i, 1≤v ∧ v≤m ∧ i≤w.H+w.fixed.length-m ∧ z=w.write v i m := by
    intro f
    have ⟨one,hm,pc,ac⟩ := bounds m ml mh
    have pe := box_prepared G s A u y d blocked lo hi walk need m par
    change afPrepared G A s f=preparedBins w.peer w.arm w.fixed w.H m at pe
    have ba := box_base G s A u y d blocked lo hi walk need m
    change f.base=(signedTake w.peer (w.H-m)).1+(signedTake w.arm (m-1)).1+((m:Int)-w.start).natAbs+w.walk at ba
    have fh : f.h=w.d+1 := rfl
    have fn : f.need=w.need := rfl
    rw [longOfFork_exact]
    simp only [pe,fh,fn,immediate_count w m one hm pc ac,locked_count w m one ac]
    simp only [lockLen,not_false_eq_true,ite_false,Nat.add_zero]
    constructor
    · rintro ⟨i,j,jp,ic,jc,aa,ll,bb,ce⟩
      have c := box_price w ok m j i ml mh (by omega) jc ic
      rw [ba] at ce
      refine ⟨j,i,by omega,jc,ic,?_⟩
      have tr : w.d+1+1=w.d+2 := by omega
      simp [tr] at ce ll
      have priceEq : z.c=w.price j i m := ce.trans c.symm
      unfold CurveBox.write
      cases z with
      | mk k p =>
        cases k
        dsimp at aa ll bb priceEq ⊢
        simp [aa,ll,bb,priceEq]
    · rintro ⟨j,i,jp,jc,ic,rfl⟩
      refine ⟨i,j,by omega,ic,jc,rfl,rfl,rfl,?_⟩
      have c := box_price w ok m j i ml mh jp jc ic
      unfold CurveBox.write
      dsimp only
      rw [ba,c]
      congr 1
  unfold boxInputs
  simp only [List.mem_flatMap,List.mem_map,mem_intRange]
  rw [raw_box_mem]
  constructor
  · rintro ⟨m,v,i,ml,mh,vp,vm,ic,e⟩
    exact ⟨_,⟨m,⟨ml,mh⟩,rfl⟩,(equivalence m ml mh).mpr ⟨v,i,vp,vm,ic,e⟩⟩
  · rintro ⟨f,⟨m,⟨ml,mh⟩,rfl⟩,h⟩
    obtain ⟨v,i,vp,vm,ic,e⟩ := (equivalence m ml mh).mp h
    exact ⟨m,v,i,ml,mh,vp,vm,ic,e⟩

theorem fast_box_to_fork (G : Scan.Adj T) (s : Nat) (A : Holes)
    (u y d blocked lo hi walk : Nat) (need : Bool) (par : ascent T y 1=u)
    (ok : (makeBox G s A u y d blocked lo hi walk need).ok) :
    WriteCover (fastBox (makeBox G s A u y d blocked lo hi walk need))
      ((boxInputs G A u y d blocked lo hi walk need).flatMap (longOfFork G s A)) := by
  intro k B
  have h := fast_box_cover _ ok k B
  simpa only [raw_box_exact G s A u y d blocked lo hi walk need par ok] using h

#print axioms raw_box_exact
#print axioms fast_box_to_fork
structure BoxSpec where
  u : Nat
  y : Nat
  d : Nat
  blocked : Nat
  lo : Nat
  hi : Nat
  walk : Nat
  need : Bool

def BoxSpec.inputs (G : Scan.Adj T) (A : Holes) (x : BoxSpec) :=
  boxInputs G A x.u x.y x.d x.blocked x.lo x.hi x.walk x.need

def BoxSpec.curve (G : Scan.Adj T) (s : Nat) (A : Holes) (x : BoxSpec) :=
  makeBox G s A x.u x.y x.d x.blocked x.lo x.hi x.walk x.need

def BoxSpec.good (G : Scan.Adj T) (s : Nat) (A : Holes) (x : BoxSpec) :=
  ascent T x.y 1=x.u ∧ (x.curve G s A).ok

def shallowSpecs (G : Scan.Adj T) (s y : Nat) (A : Holes) : List BoxSpec :=
  let b:=G.vectors A s y
  let fixed:=decide (T.par s=T.root)
  let lo:=entryLo b 0 fixed
  let hi:=entryHi b 0 fixed
  ([⟨s,y,0,0,lo,min hi (b.y0-1),4,!A (T.par s)⟩,
    ⟨s,y,0,0,max lo b.y0,min hi b.y0,2,false⟩,
    ⟨s,y,0,0,max lo (b.y0+1),hi,4,!A (T.par s)⟩] : List BoxSpec).filter
      (fun x=>decide (x.lo≤x.hi))

def deepSpecs (G : Scan.Adj T) (A : Holes) (l : List Nat) (u y : Nat) : List BoxSpec :=
  let q:=afChain A (l++[u])
  let b:=G.vectors A u y
  let lo:=entryLo b q.blocked false
  let hi:=entryHi b q.blocked false
  if lo≤hi then [⟨u,y,q.d,q.blocked,lo,hi,2*(q.d+1)+q.price,false⟩] else []

theorem shallow_spec_inputs (G : Scan.Adj T) (s y : Nat) (A : Holes) (f : ForkInput) :
    f∈(shallowSpecs G s y A).flatMap (BoxSpec.inputs G A) ↔
    f∈shallowMerged (G.vectors A s y) (decide (T.par s=T.root)) (!A (T.par s)) y := by
  let b:=G.vectors A s y
  let fixed:=decide (T.par s=T.root)
  let lo:=entryLo b 0 fixed
  let hi:=entryHi b 0 fixed
  have lp : 1≤lo := by unfold lo entryLo; dsimp only; split <;> omega
  unfold shallowSpecs shallowMerged BoxSpec.inputs boxInputs
  simp only [List.mem_flatMap,List.mem_filter,List.mem_cons,List.not_mem_nil,or_false,
    decide_eq_true_eq,List.mem_map,mem_intRange]
  change (∃ x : BoxSpec, ((x=_ ∨ x=_ ∨ x=_) ∧ x.lo≤x.hi) ∧
      ∃ m,(x.lo≤m ∧ m≤x.hi) ∧ makeInput (G.vectors A x.u x.y) x.blocked x.need x.y (x.d+1) x.walk m=f) ↔_
  constructor
  · rintro ⟨x,⟨rfl|rfl|rfl,lr⟩,m,⟨ml,mh⟩,e⟩
    · change lo≤m at ml
      change m≤min hi (b.y0-1) at mh
      have ne : m≠b.y0 := by omega
      exact ⟨m,⟨ml,show m≤hi by omega⟩,by simpa [b,ne] using e⟩
    · change max lo b.y0≤m at ml
      change m≤min hi b.y0 at mh
      have eq : m=b.y0 := by omega
      exact ⟨m,⟨show lo≤m by omega,show m≤hi by omega⟩,by simpa [b,eq] using e⟩
    · change max lo (b.y0+1)≤m at ml
      change m≤hi at mh
      have ne : m≠b.y0 := by omega
      exact ⟨m,⟨show lo≤m by omega,mh⟩,by simpa [b,ne] using e⟩
  · rintro ⟨m,⟨ml,mh⟩,e⟩
    change lo≤m at ml
    change m≤hi at mh
    by_cases bef : m<b.y0
    · refine ⟨_,⟨Or.inl rfl,?_⟩,m,⟨ml,?_⟩,?_⟩
      · change lo≤min hi (b.y0-1)
        omega
      · change m≤min hi (b.y0-1)
        omega
      · have ne : m≠b.y0 := by omega
        simpa [b,ne] using e
    · by_cases eq : m=b.y0
      · refine ⟨_,⟨Or.inr (Or.inl rfl),?_⟩,m,⟨?_,?_⟩,?_⟩
        · change max lo b.y0≤min hi b.y0; omega
        · change max lo b.y0≤m; omega
        · change m≤min hi b.y0; omega
        · simpa [b,eq] using e
      · refine ⟨_,⟨Or.inr (Or.inr rfl),?_⟩,m,⟨?_,mh⟩,?_⟩
        · change max lo (b.y0+1)≤hi; omega
        · change max lo (b.y0+1)≤m; omega
        · simpa [b,eq] using e

theorem deep_spec_inputs (G : Scan.Adj T) (A : Holes) (l : List Nat) (u y : Nat) (f : ForkInput) :
    f∈(deepSpecs G A l u y).flatMap (BoxSpec.inputs G A) ↔ f∈deepRange G A l u y := by
  unfold deepSpecs deepRange BoxSpec.inputs boxInputs rangeScan intRange
  dsimp only
  split <;> simp_all

theorem shallow_spec_good (G : Scan.Adj T) {s y : Nat} {A : Holes} {x : BoxSpec}
    (par : ascent T y 1=s) (mem : x∈shallowSpecs G s y A) : x.good G s A := by
  let b:=G.vectors A s y
  let fixed:=decide (T.par s=T.root)
  let lo:=entryLo b 0 fixed
  let hi:=entryHi b 0 fixed
  unfold shallowSpecs at mem
  simp only [List.mem_filter,List.mem_cons,List.not_mem_nil,or_false,decide_eq_true_eq] at mem
  obtain ⟨rfl|rfl|rfl,lr⟩ := mem
  all_goals
    refine ⟨par,?_⟩
    apply make_box_ok _ _ _ _ _ _ _ _ _ _ (fixed:=decide (T.par s=T.root))
    · dsimp only; omega
    · dsimp only; omega
    · exact lr

theorem deep_spec_good (G : Scan.Adj T) {s u y : Nat} {A : Holes} {l : List Nat} {x : BoxSpec}
    (par : ascent T y 1=u) (mem : x∈deepSpecs G A l u y) : x.good G s A := by
  unfold deepSpecs at mem
  dsimp only at mem
  split at mem
  · rename_i h
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨par,make_box_ok _ _ _ _ _ _ _ _ _ _ false false (Nat.le_refl _) (Nat.le_refl _) h⟩
  · simp at mem

#print axioms shallow_spec_inputs
#print axioms deep_spec_inputs
#print axioms shallow_spec_good
#print axioms deep_spec_good
def allBoxSpecs (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  (if 2≤(G.kids s).length then (G.kids s).flatMap (fun y=>shallowSpecs G s y A) else []) ++
  (G.cppDeep s).flatMap (fun z=>match z with
    | .deep l u y=>deepSpecs G A l u y
    | _=>[])

theorem all_specs_inputs (G : Scan.Adj T) (s : Nat) (A : Holes) (f : ForkInput) :
    f∈(allBoxSpecs G s A).flatMap (BoxSpec.inputs G A) ↔ f∈actualInputs G s A := by
  unfold allBoxSpecs actualInputs
  rw [List.flatMap_append,List.mem_append,List.mem_append]
  apply or_congr
  · by_cases h : 2≤(G.kids s).length
    · simp only [h,if_true,List.flatMap_assoc,List.mem_flatMap]
      constructor
      · rintro ⟨y,my,x,mx,mf⟩
        exact ⟨y,my,(shallow_spec_inputs G s y A f).mp (List.mem_flatMap.mpr ⟨x,mx,mf⟩)⟩
      · rintro ⟨y,my,mf⟩
        obtain ⟨x,mx,hf⟩ := List.mem_flatMap.mp ((shallow_spec_inputs G s y A f).mpr mf)
        exact ⟨y,my,x,mx,hf⟩
    · simp [h]
  · simp only [List.flatMap_assoc,List.mem_flatMap]
    constructor
    · rintro ⟨z,m,h⟩
      obtain ⟨l,u,y,rfl⟩ := cppDeep_only G s z m
      exact ⟨_,m,(deep_spec_inputs G A l u y f).mp (List.mem_flatMap.mpr h)⟩
    · rintro ⟨z,m,h⟩
      obtain ⟨l,u,y,rfl⟩ := cppDeep_only G s z m
      exact ⟨_,m,List.mem_flatMap.mp ((deep_spec_inputs G A l u y f).mpr h)⟩

theorem deep_par (G : Scan.Adj T) {s u y : Nat} {l : List Nat}
    (vs : T.valid s) (ns : s≠T.root) (mem : Seed.deep l u y∈G.cppDeep s) :
    ascent T y 1=u := by
  rw [G.cpp_deep vs ns] at mem
  have e := G.deep_sound vs ns mem
  cases e with
  | deep _ _ cy _ _ => exact cy.2

theorem all_specs_good (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) {x : BoxSpec} (m : x∈allBoxSpecs G s A) :
    x.good G s A := by
  unfold allBoxSpecs at m
  rcases List.mem_append.mp m with m|m
  · split at m
    · obtain ⟨y,my,hm⟩ := List.mem_flatMap.mp m
      exact shallow_spec_good G ((G.kid vs ns).mp my).2.2 hm
    · simp at m
  · obtain ⟨z,mz,hm⟩ := List.mem_flatMap.mp m
    obtain ⟨l,u,y,rfl⟩ := cppDeep_only G s z mz
    exact deep_spec_good G (deep_par G vs ns mz) hm

def selectedWrites (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  (allBoxSpecs G s A).flatMap (fun x => fastBox (x.curve G s A))

theorem selected_cover (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) : WriteCover (selectedWrites G s A) (specLongWrites G s A) := by
  intro k B
  constructor
  · rintro ⟨w,m,ek,le⟩
    obtain ⟨x,mx,mw⟩ := List.mem_flatMap.mp m
    have ⟨par,ok⟩ := all_specs_good G vs ns mx
    have h := fast_box_to_fork G s A x.u x.y x.d x.blocked x.lo x.hi x.walk x.need par ok
    obtain ⟨w',mw',eq,price⟩ := (h k B).mp ⟨w,mw,ek,le⟩
    obtain ⟨f,mf,mw''⟩ := List.mem_flatMap.mp mw'
    have ff := (all_specs_inputs G s A f).mp (List.mem_flatMap.mpr ⟨x,mx,mf⟩)
    exact ⟨w',List.mem_flatMap.mpr ⟨f,ff,mw''⟩,eq,price⟩
  · rintro ⟨w,m,ek,le⟩
    obtain ⟨f,mf,mw⟩ := List.mem_flatMap.mp m
    obtain ⟨x,mx,mf'⟩ := List.mem_flatMap.mp ((all_specs_inputs G s A f).mpr mf)
    have ⟨par,ok⟩ := all_specs_good G vs ns mx
    have h := fast_box_to_fork G s A x.u x.y x.d x.blocked x.lo x.hi x.walk x.need par ok
    obtain ⟨w',mw',eq,price⟩ := (h k B).mpr ⟨w,List.mem_flatMap.mpr ⟨f,mf',mw⟩,ek,le⟩
    exact ⟨w',List.mem_flatMap.mpr ⟨x,mx,mw'⟩,eq,price⟩

def finalEntryLabels (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  acceleratedLabels G s A (selectedWrites G s A)

theorem solves_final_entry (G : Scan.Adj T) {W : World}
    (vs : T.valid W.robot) (ns : W.robot≠T.root) (va : ValidHoles T.cutTree W.holes)
    (ha : W.holes W.robot=true) (B : Nat) :
    SolvesWithin T W B ↔
      ∃ v∈finalEntryLabels G W.robot W.holes, ∃ n,
        GreedyRun v.v (Scan.rows T W.robot W.holes) n ∧ v.c+n+T.dep W.robot≤(B:Int) :=
  accelerated_budget G vs ns va ha B (selected_cover G vs ns)

#print axioms all_specs_inputs
#print axioms deep_par
#print axioms all_specs_good
#print axioms selected_cover
#print axioms solves_final_entry
def pointerStep (f : Nat→Nat→Int) (upper : Nat→Nat) (lo i prev : Nat) :=
  let m:=min prev (upper i)
  moveLeft (f i) lo (m-lo) m

def pointerRun (f : Nat→Nat→Int) (upper : Nat→Nat) (lo : Nat) :
    Nat→Nat→Nat→List Nat
  | 0,_,_=>[]
  | k+1,i,prev =>
    let m:=pointerStep f upper lo i prev
    m::pointerRun f upper lo k (i+1) m

theorem pointer_step_exact (f : Nat→Nat→Int) (upper : Nat→Nat) (lo i prev : Nat)
    (h : prev=if i=0 then upper 0 else scanRows f upper lo (i-1)) :
    pointerStep f upper lo i prev=scanRows f upper lo i := by
  cases i with
  | zero => simp [pointerStep,scanRows,h]
  | succ i => simp [pointerStep,scanRows,h]

theorem pointer_run_exact (f : Nat→Nat→Int) (upper : Nat→Nat) (lo k i prev : Nat)
    (h : prev=if i=0 then upper 0 else scanRows f upper lo (i-1)) :
    pointerRun f upper lo k i prev=(List.range' i k).map (scanRows f upper lo) := by
  induction k generalizing i prev with
  | zero => rfl
  | succ k ih =>
    simp only [pointerRun,List.range'_succ,List.map_cons]
    have e := pointer_step_exact f upper lo i prev h
    rw [e,ih]
    simp

def carryBoxRow (w : CurveBox) (v : Nat) :=
  let lo:=max w.lo v
  let upper:=entryUpper w.H w.fixed.length w.hi
  let f:=entryRows w.peer w.arm w.fixed w.d w.H w.start v
  ((pointerRun f upper lo (w.H+w.fixed.length-lo+1) 0 (upper 0)).zipIdx).map
       (fun (m,i)=>w.write v i m)

theorem carry_box_row_exact (w : CurveBox) (v : Nat) (z : EWrite) :
    z∈carryBoxRow w v↔z∈fastBoxRow w v := by
  unfold carryBoxRow fastBoxRow
  dsimp only
  rw [pointer_run_exact _ _ _ _ _ _ (by simp),List.range'_eq_map_range]
  simp only [Nat.zero_add,List.mem_map]
  simp only [show (fun x : Nat=>x)=id from rfl,List.map_id]
  constructor
  · rintro ⟨⟨m,i⟩,hm,rfl⟩
    have h := zip_member.mp hm
    rw [List.getElem?_map] at h
    obtain ⟨j,hj,eq⟩ := Option.map_eq_some'.mp h
    have p : i<w.H+w.fixed.length-max w.lo v+1 := by
      have e := List.getElem?_eq_some_iff.mp hj
      simpa using e.1
    rw [List.getElem?_range p] at hj
    injection hj with e
    subst j
    exact ⟨i,List.mem_range.mpr p,by rw [eq]⟩
  · rintro ⟨i,mi,rfl⟩
    refine ⟨(_,i),?_,rfl⟩
    apply zip_member.mpr
    rw [List.getElem?_map,List.getElem?_range (List.mem_range.mp mi)]
    simp

def carryBox (w : CurveBox) := (intRange 1 w.hi).flatMap (carryBoxRow w)

theorem carry_box_mem (w : CurveBox) (z : EWrite) : z∈carryBox w↔z∈fastBox w := by
  unfold carryBox fastBox
  simp only [List.mem_flatMap,carry_box_row_exact]

def carrySelected (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  (allBoxSpecs G s A).flatMap (fun x=>carryBox (x.curve G s A))

theorem carry_selected_cover (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) : WriteCover (carrySelected G s A) (specLongWrites G s A) := by
  have h := selected_cover G (A:=A) vs ns
  intro k B
  simpa only [carrySelected,selectedWrites,List.mem_flatMap,carry_box_mem] using h k B

def carryEntryLabels (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  acceleratedLabels G s A (carrySelected G s A)

theorem solves_carry_entry (G : Scan.Adj T) {W : World}
    (vs : T.valid W.robot) (ns : W.robot≠T.root) (va : ValidHoles T.cutTree W.holes)
    (ha : W.holes W.robot=true) (B : Nat) :
    SolvesWithin T W B ↔
      ∃ v∈carryEntryLabels G W.robot W.holes, ∃ n,
        GreedyRun v.v (Scan.rows T W.robot W.holes) n ∧ v.c+n+T.dep W.robot≤(B:Int) :=
  accelerated_budget G vs ns va ha B (carry_selected_cover G vs ns)

#print axioms pointer_step_exact
#print axioms pointer_run_exact
#print axioms carry_box_row_exact
#print axioms carry_selected_cover
#print axioms solves_carry_entry
end P2775Temporal.AFBridge