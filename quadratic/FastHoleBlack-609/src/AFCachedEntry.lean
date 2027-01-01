import AFEntrySafe
namespace P2775Temporal.AFBridge
open Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

def bucket (lo : Int) (x : Int) : Nat := (x-lo).toNat
def bucketValue (lo : Int) (i : Nat) : Int := lo+i

def histRead (a : Array Nat) (i : Nat) := a[i]?.getD 0
def histInc (a : Array Nat) (i : Nat) :=
  a.setIfInBounds i (histRead a i+1)

def histBuild (a : Array Nat) (lo : Int) (xs : List Int) :=
  xs.foldl (fun a x=>histInc a (bucket lo x)) a

theorem hist_inc_size (a : Array Nat) (i : Nat) : (histInc a i).size=a.size :=
  Array.size_setIfInBounds

theorem hist_inc_read (a : Array Nat) (i j : Nat) (hj : j<a.size) :
    histRead (histInc a i) j=histRead a j+(if i=j then 1 else 0) := by
  unfold histRead histInc
  rw [Array.getElem?_setIfInBounds]
  by_cases e : i=j
  · subst i
    simp [hj,histRead]
  · simp [e]

theorem hist_size (a : Array Nat) (lo : Int) (xs : List Int) :
    (histBuild a lo xs).size=a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact (ih _).trans (hist_inc_size a _)

theorem hist_read (a : Array Nat) (lo : Int) (xs : List Int) (j : Nat) (hj : j<a.size) :
    histRead (histBuild a lo xs) j=histRead a j+xs.countP (fun x=>decide (bucket lo x=j)) := by
  induction xs generalizing a with
  | nil => simp [histBuild]
  | cons x xs ih =>
    change histRead (histBuild (histInc a (bucket lo x)) lo xs) j=_
    have q : j<(histInc a (bucket lo x)).size := by rw [hist_inc_size]; exact hj
    rw [ih _ q,hist_inc_read a _ _ hj]
    simp only [List.countP_cons]
    split <;> simp_all <;> omega

def histogram (lo : Int) (width : Nat) (xs : List Int) :=
  histBuild (Array.replicate width (0:Nat)) lo xs

theorem histogram_size (lo : Int) (width : Nat) (xs : List Int) :
    (histogram lo width xs).size=width := by simp [histogram,hist_size]

theorem histogram_read (lo : Int) (width : Nat) (xs : List Int) (i : Nat) (hi : i<width) :
    histRead (histogram lo width xs) i=xs.countP (fun x=>decide (bucket lo x=i)) := by
  unfold histogram
  rw [hist_read _ _ _ _ (by simpa using hi)]
  simp [histRead,Array.getElem?_replicate,hi]

def emitHistogram (lo : Int) (a : Array Nat) :=
  (List.range a.size).flatMap fun i => List.replicate (histRead a i) (bucketValue lo i)

def countingOrder (lo : Int) (width : Nat) (xs : List Int) :=
  emitHistogram lo (histogram lo width xs)

theorem bucket_inverse {lo x : Int} (h : lo≤x) : bucketValue lo (bucket lo x)=x := by
  unfold bucketValue bucket; omega

theorem value_bucket (lo : Int) (i : Nat) : bucket lo (bucketValue lo i)=i := by
  unfold bucketValue bucket; omega

theorem hist_count_v (lo x : Int) (xs : List Int)
    (h : ∀ y∈xs, lo≤y) (hx : lo≤x) :
    xs.countP (fun y=>decide (bucket lo y=bucket lo x))=xs.count x := by
  rw [List.count_eq_countP]
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have hy := h y (by simp)
    have hh := ih (fun z m=>h z (by simp [m]))
    have e : bucket lo y=bucket lo x↔y=x := by
      constructor
      · intro m
        exact (bucket_inverse hy).symm.trans ((congrArg (bucketValue lo) m).trans (bucket_inverse hx))
      · intro m; simp [m]
    simp [List.countP_cons,e,hh]

#print axioms hist_inc_read
#print axioms hist_read
#print axioms histogram_read
#print axioms bucket_inverse
#print axioms hist_count_v
theorem emit_count_aux (lo : Int) (a : Array Nat) (is : List Nat) (j : Nat)
    (nd : is.Nodup) :
    (is.flatMap (fun i=>List.replicate (histRead a i) (bucketValue lo i))).count (bucketValue lo j)=
      if j∈is then histRead a j else 0 := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons,List.count_append,List.count_replicate,ih (List.nodup_cons.mp nd).2]
    have e : bucketValue lo i=bucketValue lo j↔i=j := by unfold bucketValue; omega
    by_cases h : i=j
    · subst i
      simp [List.nodup_cons.mp nd]
    · have h' : j≠i := fun q=>h q.symm
      simp [h,h',e]

theorem emit_sorted (lo : Int) (a : Array Nat) :
    (emitHistogram lo a).Pairwise (fun x y=>x≤y) := by
  unfold emitHistogram
  rw [List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro i _
    apply List.pairwise_replicate.mpr
    exact Or.inr (Int.le_refl _)
  · apply List.Pairwise.imp (R:=fun i j : Nat=>i<j) _ List.pairwise_lt_range
    intro i j h x mx y my
    have e := (List.mem_replicate.mp mx).2
    have f := (List.mem_replicate.mp my).2
    rw [e,f]
    unfold bucketValue; omega

theorem emit_mem_bound (lo : Int) (a : Array Nat) {x : Int} (m : x∈emitHistogram lo a) :
    lo≤x ∧ bucket lo x<a.size := by
  obtain ⟨i,mi,mx⟩ := List.mem_flatMap.mp m
  have e := (List.mem_replicate.mp mx).2
  rw [e,value_bucket]
  change lo≤lo+i ∧ i<a.size
  exact ⟨by omega,List.mem_range.mp mi⟩

theorem counting_perm (lo : Int) (width : Nat) (xs : List Int)
    (h : ∀ x∈xs, lo≤x ∧ bucket lo x<width) :
    (countingOrder lo width xs).Perm xs := by
  apply List.perm_iff_count.mpr
  intro x
  by_cases h1 : lo≤x ∧ bucket lo x<width
  · let j:=bucket lo x
    have q : bucketValue lo j=x := bucket_inverse h1.1
    unfold countingOrder emitHistogram
    rw [←q,emit_count_aux lo _ _ j List.nodup_range,histogram_size]
    simp only [List.mem_range,show j<width from h1.2,if_true]
    rw [histogram_read _ _ _ _ h1.2,q]
    exact hist_count_v lo x xs (fun y m=>(h y m).1) h1.1
  · have n1 : ¬x∈xs := fun m=>h1 (h x m)
    have n2 : ¬x∈countingOrder lo width xs := by
      intro m
      obtain ⟨hl,hb⟩ := emit_mem_bound lo (histogram lo width xs) m
      rw [histogram_size] at hb
      exact h1 ⟨hl,hb⟩
    rw [List.count_eq_zero_of_not_mem n1,List.count_eq_zero_of_not_mem n2]

theorem counting_exact (lo : Int) (width : Nat) (xs : List Int)
    (h : ∀ x∈xs, lo≤x ∧ bucket lo x<width) :
    countingOrder lo width xs=signedOrder xs :=
  List.Perm.eq_of_sorted (fun a b _ _ h k=>by omega) (emit_sorted _ _)
    (signedOrder_sorted _) ((counting_perm lo width xs h).trans (signedOrder_perm xs).symm)

theorem counting_output_length (lo : Int) (width : Nat) (xs : List Int)
    (h : ∀ x∈xs, lo≤x ∧ bucket lo x<width) :
    (countingOrder lo width xs).length=xs.length := (counting_perm lo width xs h).length_eq

#print axioms emit_count_aux
#print axioms emit_sorted
#print axioms emit_mem_bound
#print axioms counting_perm
#print axioms counting_exact
#print axioms counting_output_length
def spanStep (mn mx : Int) (x : Int) := (min mn x,max mx x)
def extent (xs : List Int) : Int×Int :=
  match xs with
  | []=> (0,0)
  | x::rest => rest.foldl (fun p x=>spanStep p.1 p.2 x) (x,x)

theorem extent_fold (xs : List Int) (mn mx : Int) (h : mn≤mx) :
    let p:=xs.foldl (fun p x=>spanStep p.1 p.2 x) (mn,mx)
    p.1≤mn ∧ mx≤p.2 ∧ (∀ x∈xs, p.1≤x ∧ x≤p.2) ∧
    (p.1=mn ∨ p.1∈xs) ∧ (p.2=mx ∨ p.2∈xs) := by
  induction xs generalizing mn mx with
  | nil => simp [h]
  | cons x xs ih =>
    dsimp only [List.foldl_cons]
    let l:=min mn x
    let r:=max mx x
    have e := ih l r (by dsimp [l,r]; omega)
    let p:=xs.foldl (fun p x=>spanStep p.1 p.2 x) (l,r)
    change p.1≤mn ∧ mx≤p.2 ∧ (∀ y∈x::xs,p.1≤y ∧ y≤p.2) ∧
      (p.1=mn ∨ p.1∈x::xs) ∧ (p.2=mx ∨ p.2∈x::xs)
    change p.1≤l ∧ r≤p.2 ∧ (∀ y∈xs,p.1≤y ∧ y≤p.2) ∧
      (p.1=l ∨ p.1∈xs) ∧ (p.2=r ∨ p.2∈xs) at e
    obtain ⟨lo,hi,all,lp,rp⟩ := e
    have lm : l≤mn := by dsimp [l]; omega
    have lx : l≤x := by dsimp [l]; omega
    have rm : mx≤r := by dsimp [r]; omega
    have rx : x≤r := by dsimp [r]; omega
    refine ⟨Int.le_trans lo lm,Int.le_trans rm hi,?_,?_,?_⟩
    · intro y my
      rcases List.mem_cons.mp my with rfl|m
      · exact ⟨Int.le_trans lo lx,Int.le_trans rx hi⟩
      · exact all y m
    · rcases lp with h|m
      · by_cases test : mn≤x
        · have eq : l=mn := by simp [l,Int.min_def,test]
          exact Or.inl (h.trans eq)
        · have eq : l=x := by simp [l,Int.min_def,test]
          exact Or.inr (List.mem_cons.mpr (Or.inl (h.trans eq)))
      · exact Or.inr (List.mem_cons.mpr (Or.inr m))
    · rcases rp with h|m
      · by_cases test : mx≤x
        · have eq : r=x := by simp [r,Int.max_def,test]
          exact Or.inr (List.mem_cons.mpr (Or.inl (h.trans eq)))
        · have eq : r=mx := by simp [r,Int.max_def,test]
          exact Or.inl (h.trans eq)
      · exact Or.inr (List.mem_cons.mpr (Or.inr m))

theorem extent_bounds (xs : List Int) (ne : xs≠[]) :
    (∀ x∈xs, (extent xs).1≤x ∧ x≤(extent xs).2) ∧
      (extent xs).1∈xs ∧ (extent xs).2∈xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨lo,hi,all,l,r⟩ := extent_fold xs x x (Int.le_refl x)
    unfold extent
    refine ⟨?_,?_,?_⟩
    · intro y my
      rcases List.mem_cons.mp my with rfl|m
      · exact ⟨lo,hi⟩
      · exact all y m
    · exact List.mem_cons.mpr l
    · exact List.mem_cons.mpr r

def countActual (xs : List Int) :=
  if xs.length<2 then xs else
  let e:=extent xs
  countingOrder e.1 (e.2-e.1+1).toNat xs

theorem count_actual_exact (xs : List Int) : countActual xs=signedOrder xs := by
  unfold countActual
  split
  · rename_i small
    apply List.Perm.eq_of_sorted (fun a b _ _ h k=>by omega) _ (signedOrder_sorted _)
      (signedOrder_perm xs).symm
    cases xs with
    | nil => simp
    | cons x xs =>
      have e : xs=[] := by apply List.length_eq_zero_iff.mp; simp at small; omega
      simp [e]
  · rename_i h
    have ne : xs≠[] := by intro z; simp [z] at h
    obtain ⟨bounds,l,r⟩ := extent_bounds xs ne
    apply counting_exact
    intro x m
    obtain ⟨lo,hi⟩ := bounds x m
    refine ⟨lo,?_⟩
    unfold bucket; omega

theorem extent_range (xs : List Int) (n : Nat) (ne : xs≠[])
    (h : ∀ x∈xs, -(n:Int)≤x ∧ x≤n) :
    ((extent xs).2-(extent xs).1+1).toNat≤2*n+1 := by
  obtain ⟨_,l,r⟩ := extent_bounds xs ne
  have a := h _ l
  have b := h _ r
  omega

def countingWork (xs : List Int) (lo : Int) (width : Nat) :=
  -- min/max pass + zero histogram + increments + bucket-loop + emit
  xs.length + width + xs.length + width + (countingOrder lo width xs).length

theorem counting_work (xs : List Int) (lo : Int) (width : Nat)
    (h : ∀ x∈xs, lo≤x ∧ bucket lo x<width) :
    countingWork xs lo width=3*xs.length+2*width := by
  unfold countingWork
  rw [counting_output_length _ _ _ h]
  omega

theorem actual_sort_work (xs : List Int) (n : Nat) (h : ∀ x∈xs, -(n:Int)≤x ∧ x≤n)
    (ne : xs≠[]) :
    countingWork xs (extent xs).1 ((extent xs).2-(extent xs).1+1).toNat ≤
      3*xs.length+4*n+2 := by
  obtain ⟨bounds,l,r⟩ := extent_bounds xs ne
  rw [counting_work]
  · have z := extent_range xs n ne h
    omega
  · intro x m
    have z := bounds x m
    refine ⟨z.1,?_⟩
    unfold bucket; omega

#print axioms extent_fold
#print axioms extent_bounds
#print axioms count_actual_exact
#print axioms counting_work
#print axioms actual_sort_work
def countingNat (xs : List Nat) := (countActual (xs.map Int.ofNat)).map Int.toNat

theorem countingNat_exact (xs : List Nat) : countingNat xs=ordered xs := by
  unfold countingNat
  rw [count_actual_exact]
  have perm := (signedOrder_perm (xs.map Int.ofNat)).map Int.toNat
  have eq : (xs.map Int.ofNat).map Int.toNat=xs := by simp [List.map_map,Function.comp_def]
  rw [eq] at perm
  apply List.Perm.eq_of_sorted (le:=fun a b : Nat=>a≤b) (fun a b _ _ h k=>by omega) _ (nearest_order _ _)
    (perm.trans (nearest_perm id xs).symm)
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (signedOrder_sorted _)
  intros a b h; omega

def takeDepth (xs : List Int) (m d : Nat) : Nat×List Nat :=
  (prepFee (xs.take m) (xs.drop m),countingNat ((xs.take m).map (fun x=>d+x.natAbs)))

theorem take_depth_exact (xs : List Int) (m d : Nat) :
    takeDepth xs m d=((signedTake xs m).1,(signedTake xs m).2.map (fun x=>d+x)) := by
  unfold takeDepth signedTake prepFee
  simp only [countingNat_exact]
  congr 1
  have eq : (xs.take m).map (fun x=>d+x.natAbs)=((xs.take m).map Int.natAbs).map (fun x=>d+x) := by simp [List.map_map,Function.comp_def]
  rw [eq]
  apply List.Perm.eq_of_sorted (le:=fun a b : Nat=>a≤b) (fun a b _ _ h k=>by omega) (nearest_order _ _) _ 
  · exact (nearest_perm id _).trans (((nearest_perm id _).map _).symm)
  · apply List.pairwise_map.mpr
    exact (nearest_order id _).imp (fun h=>Nat.add_le_add_left h d)

def prefixArray (xs : List Nat) (base : Nat) : Array Nat :=
  (running (countingNat xs) base).toArray

theorem prefix_array_size (xs : List Nat) (base : Nat) :
    (prefixArray xs base).size=xs.length+1 := by
  unfold prefixArray
  rw [countingNat_exact]
  simp [running_spec,ordered,(nearest_perm id xs).length_eq]

theorem prefix_array_exact (xs : List Nat) (base i : Nat) (hi : i≤xs.length) :
    (prefixArray xs base)[i]?=some (base+bill xs i) := by
  unfold prefixArray
  rw [countingNat_exact]
  have lim : i≤(ordered xs).length := by unfold ordered; rw [(nearest_perm id _).length_eq]; exact hi
  have e := (running_spec (ordered xs) base).2 i lim
  rw [← Array.getElem?_toList]
  simpa [bill,weight,ordered] using e

def pricesAY (w : CurveBox) (m : Nat) : Array Nat×Array Nat :=
  let p:=takeDepth w.peer (w.H-m) w.d
  let y:=takeDepth w.arm (m-1) (w.d+1)
  let c:=p.1+y.1+((m:Int)-w.start).natAbs+w.walk
  (prefixArray (p.2++w.fixed) c,prefixArray ((w.d+1)::y.2) 0)

theorem AY_size (w : CurveBox) (ok : w.ok) {m : Nat} (ml : w.lo≤m) (mh : m≤w.hi) :
    (pricesAY w m).1.size=w.H+w.fixed.length-m+1 ∧ (pricesAY w m).2.size=m+1 := by
  obtain ⟨po,ao,l,lp,lh,eh,ea⟩ := ok
  have p := take_count w.peer (w.H-m) (by omega)
  have a := take_count w.arm (m-1) (by omega)
  unfold pricesAY
  dsimp only
  simp only [prefix_array_size,take_depth_exact,List.length_append,List.length_map,List.length_cons,p,a]
  omega

theorem AY_values (w : CurveBox) (ok : w.ok) {m v i : Nat}
    (ml : w.lo≤m) (mh : m≤w.hi) (vp : 1≤v) (vm : v≤m)
    (ic : i≤w.H+w.fixed.length-m) :
    ((pricesAY w m).1[i]?.getD 0:Int)+((pricesAY w m).2[v]?.getD 0:Int)=
      entryCurve w.peer w.arm w.fixed w.d w.H w.start v i m+w.walk := by
  obtain ⟨po,ao,l,lp,lh,eh,ea⟩ := ok
  have p := take_count w.peer (w.H-m) (by omega)
  have a := take_count w.arm (m-1) (by omega)
  have e := curve_code_price w.peer w.arm w.fixed w.d w.H w.start v i m (by omega) (by omega)
    (by omega) (by omega) (by omega) vm
  unfold pricesAY
  dsimp only
  rw [take_depth_exact,take_depth_exact,prefix_array_exact,prefix_array_exact]
  · simp only [Option.getD_some,Nat.zero_add,Int.natCast_add]
    have permA : ((signedTake w.peer (w.H-m)).2.map (fun x=>w.d+x)++w.fixed).Perm
        (w.fixed++(signedTake w.peer (w.H-m)).2.map (fun x=>x+w.d)) := by
      rw [show (fun x : Nat=>w.d+x)=(fun x=>x+w.d) from funext (fun x=>Nat.add_comm _ _)]
      exact List.perm_append_comm
    have permY : ((w.d+1)::(signedTake w.arm (m-1)).2.map (fun x=>w.d+1+x))=
        ((w.d+1)::(signedTake w.arm (m-1)).2.map (fun x=>x+(w.d+1))) := by
      rw [show (fun x : Nat=>w.d+1+x)=(fun x=>x+(w.d+1)) from funext (fun x=>Nat.add_comm _ _)]
    have be : bill ((signedTake w.peer (w.H-m)).2.map (fun x=>w.d+x)++w.fixed) i=
        bill (w.fixed++(signedTake w.peer (w.H-m)).2.map (fun x=>x+w.d)) i := by
      unfold bill
      rw [show nearest id _=nearest id _ from ordered_perm permA]
    rw [be,permY,e]
    have ab := signed_abs ((m:Int)-w.start)
    omega
  · simp only [List.length_cons,List.length_map,a]; omega
  · simp only [List.length_append,List.length_map,p]; omega

def buildAY (w : CurveBox) : Array (Array Nat×Array Nat) :=
  Array.ofFn (fun j : Fin (w.hi+1)=>if w.lo≤j.val then pricesAY w j else (#[],#[]))

theorem AY_get (w : CurveBox) (m : Nat) (lo : w.lo≤m) (hi : m≤w.hi) :
    (buildAY w)[m]?=some (pricesAY w m) := by
  unfold buildAY
  simp [Array.getElem?_ofFn,lo,show m<w.hi+1 by omega]

def AYCost (t : Array (Array Nat×Array Nat)) (v i m : Nat) : Int :=
  let p:=t[m]?.getD (#[],#[])
  (p.1[i]?.getD 0:Int)+(p.2[v]?.getD 0:Int)

theorem cached_AY_exact (w : CurveBox) (ok : w.ok) {m v i : Nat}
    (ml : w.lo≤m) (mh : m≤w.hi) (vp : 1≤v) (vm : v≤m) (ic : i≤w.H+w.fixed.length-m) :
    AYCost (buildAY w) v i m=entryCurve w.peer w.arm w.fixed w.d w.H w.start v i m+w.walk := by
  unfold AYCost
  rw [AY_get w m ml mh]
  exact AY_values w ok ml mh vp vm ic

#print axioms countingNat_exact
#print axioms take_depth_exact
#print axioms prefix_array_size
#print axioms prefix_array_exact
#print axioms AY_size
#print axioms AY_values
#print axioms AY_get
#print axioms cached_AY_exact
theorem move_left_shift (f g : Nat→Int) (lo m fuel : Nat) (c : Int)
    (ml : lo≤m) (h : ∀ j, lo≤j→j≤m→g j=f j+c) :
    moveLeft g lo fuel m=moveLeft f lo fuel m := by
  induction fuel generalizing m with
  | zero => rfl
  | succ fuel ih =>
    simp only [moveLeft]
    by_cases e : m>lo
    · have eq : (g (m-1)≤g m)↔f (m-1)≤f m := by
        rw [h (m-1) (by omega) (by omega),h m ml (Nat.le_refl _)]
        omega
      simp only [e,true_and,eq]
      split
      · exact ih _ (by omega) (fun j a b=>h j a (by omega))
      · rfl
    · simp [e]

def cachedRows (w : CurveBox) (v : Nat) := fun i m=>AYCost (buildAY w) v i m

theorem cached_row_val (w : CurveBox) (ok : w.ok) {v i m : Nat}
    (vp : 1≤v) (ml : max w.lo v≤m) (mh : m≤entryUpper w.H w.fixed.length w.hi i) :
    cachedRows w v i m=entryRows w.peer w.arm w.fixed w.d w.H w.start v i m+w.walk := by
  unfold entryUpper at mh
  have hh := ok.2.2.2.2.2.1
  unfold cachedRows entryRows
  exact cached_AY_exact w ok (by omega) (by omega) vp (by omega) (by omega)

theorem cached_scan_exact (w : CurveBox) (ok : w.ok) (v : Nat) (vp : 1≤v) (vh : v≤w.hi) :
    let lo:=max w.lo v
    let U:=entryUpper w.H w.fixed.length w.hi
    ∀ i≤w.H+w.fixed.length-lo,
      scanRows (cachedRows w v) U lo i=
       scanRows (entryRows w.peer w.arm w.fixed w.d w.H w.start v) U lo i := by
  intro lo U i
  induction i with
  | zero =>
    intro ic
    have dom : lo≤U 0 := by
      change lo≤entryUpper w.H w.fixed.length w.hi 0
      unfold entryUpper
      have e := ok.2.2.2.2.1
      have eh := ok.2.2.2.2.2.1
      dsimp [lo]; omega
    simp only [scanRows]
    exact move_left_shift _ _ _ _ _ w.walk dom (fun j a b=>cached_row_val w ok vp a b)
  | succ i ih =>
    intro ic
    have prev := ih (by omega)
    have lm := curve_box_min w ok v i vp vh (by omega)
    let m:=min (scanRows (entryRows w.peer w.arm w.fixed w.d w.H w.start v) U lo i) (U (i+1))
    have dom : lo≤U (i+1) := by
      change lo≤entryUpper w.H w.fixed.length w.hi (i+1)
      unfold entryUpper
      have lh := ok.2.2.2.2.1
      dsimp [lo] at ic ⊢; omega
    have lprev : lo≤scanRows (entryRows w.peer w.arm w.fixed w.d w.H w.start v) U lo i := by
      dsimp [lo,U]
      omega
    have mm : lo≤m := by dsimp [m]; omega
    simp only [scanRows,prev]
    change moveLeft (cachedRows w v (i+1)) lo (m-lo) m=_
    apply move_left_shift _ _ _ _ _ w.walk mm
    intro j jl jh
    have e : m≤U (i+1) := Nat.min_le_right _ _
    exact cached_row_val w ok vp jl (Nat.le_trans jh e)

def cachedWrite (w : CurveBox) (v i m : Nat) :=
  let q:=probeFlag w.need 0
  EWrite.mk ⟨w.d+1+v,i+q,q⟩
       (AYCost (buildAY w) v i m+((w.d+1)*(w.d+2)/2:Nat)+i+v)

theorem cached_write_exact (w : CurveBox) (ok : w.ok) {v i m : Nat}
    (vp : 1≤v) (ml : max w.lo v≤m) (mh : m≤entryUpper w.H w.fixed.length w.hi i) :
    cachedWrite w v i m=w.write v i m := by
  unfold cachedWrite CurveBox.write CurveBox.price
  have e := cached_row_val w ok vp ml mh
  unfold cachedRows entryRows at e
  rw [e]

def cachedBoxRow (w : CurveBox) (v : Nat) :=
  let lo:=max w.lo v
  let upper:=entryUpper w.H w.fixed.length w.hi
  let f:=cachedRows w v
  ((pointerRun f upper lo (w.H+w.fixed.length-lo+1) 0 (upper 0)).zipIdx).map
      (fun (m,i)=>cachedWrite w v i m)

theorem cached_box_row_exact (w : CurveBox) (ok : w.ok) (v : Nat)
    (vp : 1≤v) (vh : v≤w.hi) : cachedBoxRow w v=carryBoxRow w v := by
  unfold cachedBoxRow carryBoxRow
  dsimp only
  rw [pointer_run_exact (cachedRows w v) _ _ _ 0 _ (by simp),
      pointer_run_exact (entryRows w.peer w.arm w.fixed w.d w.H w.start v) _ _ _ 0 _ (by simp)]
  have e :
      (List.range' 0 (w.H+w.fixed.length-max w.lo v+1)).map
        (scanRows (cachedRows w v) (entryUpper w.H w.fixed.length w.hi) (max w.lo v)) =
      (List.range' 0 (w.H+w.fixed.length-max w.lo v+1)).map
        (scanRows (entryRows w.peer w.arm w.fixed w.d w.H w.start v) (entryUpper w.H w.fixed.length w.hi) (max w.lo v)) := by
    apply List.map_congr_left
    intro i m
    have h := List.mem_range'_1.mp m
    exact cached_scan_exact w ok v vp vh i (by omega)
  rw [e]
  apply List.map_congr_left
  intro p mp
  rcases p with ⟨m,i⟩
  have hh := zip_member.mp mp
  rw [List.getElem?_map] at hh
  obtain ⟨j,hj,eq⟩ := Option.map_eq_some'.mp hh
  have lim : i<w.H+w.fixed.length-max w.lo v+1 := by
    have ee := List.getElem?_eq_some_iff.mp hj
    simpa using ee.1
  rw [List.range'_eq_map_range,List.getElem?_map,List.getElem?_range lim] at hj
  simp at hj
  subst j
  subst m
  have h := curve_box_min w ok v i vp vh (by omega)
  dsimp only at h
  apply cached_write_exact w ok vp
  · omega
  · change scanRows (entryRows w.peer w.arm w.fixed w.d w.H w.start v) (entryUpper w.H w.fixed.length w.hi) (max w.lo v) i ≤ min w.hi (w.H+w.fixed.length-i)
    have eh := ok.2.2.2.2.2.1
    omega

def cachedBox (w : CurveBox) := (intRange 1 w.hi).flatMap (cachedBoxRow w)

theorem cached_box_exact (w : CurveBox) (ok : w.ok) :
    cachedBox w=carryBox w := by
  unfold cachedBox carryBox
  apply congrArg List.flatten
  apply List.map_congr_left
  intro v m
  obtain ⟨vp,vh⟩ := mem_intRange.mp m
  exact cached_box_row_exact w ok v vp vh

def cachedSelected (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  (allBoxSpecs G s A).flatMap (fun x=>cachedBox (x.curve G s A))

theorem cached_selected_exact (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) :
    cachedSelected G s A=carrySelected G s A := by
  unfold cachedSelected carrySelected
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x m
  exact cached_box_exact _ (all_specs_good G vs ns m).2

def cachedEntryLabels (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  acceleratedLabels G s A (cachedSelected G s A)

theorem solves_cached_entry (G : Scan.Adj T) {W : World}
    (vs : T.valid W.robot) (ns : W.robot≠T.root) (va : ValidHoles T.cutTree W.holes)
    (ha : W.holes W.robot=true) (B : Nat) :
    SolvesWithin T W B ↔
      ∃ v∈cachedEntryLabels G W.robot W.holes, ∃ n,
        GreedyRun v.v (Scan.rows T W.robot W.holes) n ∧ v.c+n+T.dep W.robot≤(B:Int) := by
  unfold cachedEntryLabels
  rw [cached_selected_exact G vs ns]
  exact solves_carry_entry G vs ns va ha B

#print axioms move_left_shift
#print axioms cached_row_val
#print axioms cached_scan_exact
#print axioms cached_write_exact
#print axioms cached_box_row_exact
#print axioms cached_selected_exact
#print axioms solves_cached_entry
def cachedWriteWith (t : Array (Array Nat×Array Nat)) (w : CurveBox) (v i m : Nat) :=
  let q:=probeFlag w.need 0
  EWrite.mk ⟨w.d+1+v,i+q,q⟩ (AYCost t v i m+((w.d+1)*(w.d+2)/2:Nat)+i+v)

def cachedBoxRowWith (t : Array (Array Nat×Array Nat)) (w : CurveBox) (v : Nat) :=
  let lo:=max w.lo v
  let upper:=entryUpper w.H w.fixed.length w.hi
  let f:=fun i m=>AYCost t v i m
  ((pointerRun f upper lo (w.H+w.fixed.length-lo+1) 0 (upper 0)).zipIdx).map
      (fun (m,i)=>cachedWriteWith t w v i m)

-- This is the version with one explicit construction per box: the concrete
-- immutable array table is passed to every pointer query and every emit.
def buildOnceBox (w : CurveBox) :=
  let table := buildAY w
  (intRange 1 w.hi).flatMap (cachedBoxRowWith table w)

theorem build_once_exact (w : CurveBox) : buildOnceBox w=cachedBox w := rfl

def buildOnceSelected (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  (allBoxSpecs G s A).flatMap (fun x=>buildOnceBox (x.curve G s A))

theorem build_once_selected_exact (G : Scan.Adj T) (s : Nat) (A : Holes) :
    buildOnceSelected G s A=cachedSelected G s A := rfl

def oneTableEntryLabels (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  acceleratedLabels G s A (buildOnceSelected G s A)

theorem solves_one_table_entry (G : Scan.Adj T) {W : World}
    (vs : T.valid W.robot) (ns : W.robot≠T.root) (va : ValidHoles T.cutTree W.holes)
    (ha : W.holes W.robot=true) (B : Nat) :
    SolvesWithin T W B ↔
      ∃ v∈oneTableEntryLabels G W.robot W.holes, ∃ n,
        GreedyRun v.v (Scan.rows T W.robot W.holes) n ∧ v.c+n+T.dep W.robot≤(B:Int) :=
  solves_cached_entry G vs ns va ha B

#print axioms build_once_exact
#print axioms build_once_selected_exact
#print axioms solves_one_table_entry
end P2775Temporal.AFBridge