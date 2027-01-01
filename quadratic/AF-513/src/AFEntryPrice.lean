import AFDirectory
import CountedEntry
namespace P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Pay

def DirectCodePrice (T : RootedTree) (s : Nat) (A : Holes) (j : Nat) :=
  bill ((rearPoints T s A).map (T.cutTree.distance s)) j+j

theorem direct_code_price (T : RootedTree) (s : Nat) (A : Holes) (j : Nat)
    (cap : j≤(rearPoints T s A).length) :
    DirectCodePrice T s A j=lockedPrice T s A j := by
  unfold DirectCodePrice lockedPrice
  have ord : ((nearest (T.cutTree.distance s) (rearPoints T s A)).map (T.cutTree.distance s)).Pairwise (fun x y=>x≤y) :=
    List.pairwise_map.mpr (nearest_order _ _)
  have e := sorted_bill ord ((nearest_perm (T.cutTree.distance s) (rearPoints T s A)).map _) (by simpa using cap)
  rw [←e]
  simp [weight,List.map_take,Function.comp_def]

theorem direct_offer {T : RootedTree} {s : Nat} {A : Holes} (j : Nat)
    (cap : j≤(rearPoints T s A).length) :
    ArithmeticOffer T s A ⟨0,j,0,false⟩ (DirectCodePrice T s A j) := by
  exact Or.inl ⟨rfl,rfl,rfl,cap,direct_code_price T s A j cap⟩

theorem direct_initial (j : Nat) : initial ⟨0,j,0,false⟩ = ⟨0,j,0⟩ := by
  simp [initial,norm]

def prepU (h : Nat) (r : Pay) : Int :=
  match r with
  | NONE => 0
  | G => 2-(h:Int)
  | S => (h:Int)+2
  | Y => 6-(h:Int)
  | F => (h:Int)+2

def prepS (z : Pay) : Int :=
  match z with
  | NONE => 0
  | G => 3
  | S => 1
  | Y => 3
  | F => 3

theorem pay_capacity_count (p q : Pay) :
  ((payCounts p q).cg + (payCounts p q).cs + (payCounts p q).cy + payFront p q)
   = (payLayers h p q).length := by
  cases p <;> cases q <;> rfl

theorem positive_prefix (xs : List Nat) (k : Nat) (cap : k≤xs.length) 
    (pos : ∀ x∈xs, 0<x) : k≤(xs.take k).sum := by
  induction xs generalizing k with
  | nil => simp at cap; simp [cap]
  | cons a as ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h : 0<a := pos a (by simp)
      have z := ih k (by simp at cap; omega) (fun x m=>pos x (by simp [m]))
      simp
      omega

theorem shifted_prefix (xs : List Nat) (k d : Nat) (cap : k≤xs.length) :
    ((xs.map (·+d)).take k).sum=(xs.take k).sum+k*d := by
  induction xs generalizing k with
  | nil => simp at cap; simp [cap]
  | cons a as ih =>
    cases k with
    | zero => simp
    | succ k =>
      have z := ih k (by simp at cap; omega)
      simp [List.take_succ_cons,z,Nat.succ_mul]
      omega

theorem pay_constants (v : Bins) (h : Nat) (r z : Pay)
    (hp : 1≤h) (fit : v.fits (payCounts r z))
    (low : ∀ x∈v.G, 0<x) (los : ∀ x∈v.S, 0<x)
    (loy : ∀ x∈v.Y, 0<x) :
    ((v.prefixSum (payCounts r z)+extras h r z-discount r z+
      2*(payLayers h r z).length : Nat):Int) =
    ((v.shifted h).prefixSum (payCounts r z):Int)+prepU h r+prepS z := by
  let k := payCounts r z
  have g := positive_prefix v.G k.cg fit.1 low
  have s := positive_prefix v.S k.cs fit.2.1 los
  have y := positive_prefix v.Y k.cy fit.2.2 loy
  have e := shifted_prefix v.G k.cg (h-1) fit.1
  have f := shifted_prefix v.Y k.cy (h-1) fit.2.2
  have hd : discount r z≤k.cg+k.cs := by 
    cases r <;> cases z <;> decide
  have hb : discount r z≤v.prefixSum k+extras h r z := by
    unfold Bins.prefixSum
    omega
  rw [Int.natCast_add,Int.ofNat_sub hb]
  simp only [Bins.prefixSum,Bins.shifted,e,f,Int.natCast_add]
  dsimp [k] at *
  cases r <;> cases z <;>
    simp [payCounts,Pay.hit,payLayers,Pay.on,extras,Pay.extra,discount,prepU,prepS] at *
  all_goals omega
#print axioms direct_code_price
#print axioms direct_offer
#print axioms direct_initial
#print axioms positive_prefix
#print axioms shifted_prefix
#print axioms pay_constants
def probeFlag (need : Bool) (loans : Nat) : Nat :=
  if need && loans==0 then 1 else 0

theorem code_initial (a l b : Nat) (need : Bool) :
    initial ⟨a,l,-(b:Int),need⟩ =
       ⟨(a+probeFlag need b : Nat),l,(b+probeFlag need b : Nat)⟩ := by
  cases need <;> by_cases hb : b=0 <;> simp [initial,norm,probeSeed,probeQ,probeFlag,hb,Int.max_def] <;>
    repeat' first | omega | split

theorem code_first_cut (a l b : Nat) (need : Bool) :
    cut (initial ⟨a,l,-(b:Int),need⟩) =
      (a+l+b : Nat)+2*(probeFlag need b : Int) := by
  rw [code_initial]
  simp [cut]
  omega

theorem pay_entry_price (v : Bins) (h base : Nat) (r z : Pay) (a l : Nat)
    (hp : 1≤h) (fit : v.fits (payCounts r z))
    (low : ∀ x∈v.G, 0<x) (los : ∀ x∈v.S, 0<x)
    (loy : ∀ x∈v.Y, 0<x) :
    (entryPrice v h base r z a l : Int) =
      (base:Int)+((v.shifted h).prefixSum (payCounts r z):Int)+prepU h r+prepS z+
      bill (priceRow v h r z true) a+bill (priceRow v h r z false) l+
      a+l+payFront r z := by
  have e := pay_constants v h r z hp fit low los loy
  simp only [entryPrice,numericFee,Int.natCast_add] at *
  omega
#print axioms code_initial
#print axioms code_first_cut
#print axioms pay_entry_price
theorem direct_depths (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (ha : A s=true) :
    ((0::G.sideDepths A s)).Perm ((rearPoints T s A).map (T.cutTree.distance s)) := by
  have e := G.base_perm vs ns ha
  exact (List.perm_append_comm (l₁:=[0]) (l₂:=G.sideDepths A s)).trans e

theorem direct_sorted_code (G : Scan.Adj T) {s : Nat} {A : Holes} {xs : List Nat} {j : Nat}
    (vs : T.valid s) (ns : s≠T.root) (ha : A s=true)
    (ord : xs.Pairwise (fun x y=>x≤y)) (perm : xs.Perm (0::G.sideDepths A s)) (cap : j≤xs.length) :
    ArithmeticOffer T s A ⟨0,j,0,false⟩ ((xs.take j).sum+j) := by
  have p := perm.trans (direct_depths G vs ns ha)
  have len := p.length_eq
  rw [List.length_map] at len
  have c : j≤(rearPoints T s A).length := by omega
  have eq := sorted_bill ord p (by simpa using c)
  simp [weight] at eq
  rw [eq]
  exact direct_offer j c
#print axioms direct_depths
#print axioms direct_sorted_code
theorem release_centers (h : Nat) :
    ((List.range' 1 h).map (fun i=>h-i)) = (List.range h).reverse := by
  rw [List.range'_eq_map_range,List.map_map]
  have eq : List.range' 0 h=List.range h := by simp [List.range'_eq_map_range]
  rw [← eq,List.reverse_range']
  rw [eq]
  apply List.map_congr_left
  intro x hx
  simp [Function.comp_def]
  omega

theorem range_release_perm (h : Nat) :
    ((List.range' 1 h).map (fun i=>h-i)).Perm (List.range h) := by
  rw [release_centers]
  exact List.reverse_perm _

theorem no_stop_release (h : Nat) :
    relPrices h [] true=[] ∧ (relPrices h [] false).Perm (List.range h) := by
  simp [relPrices,relFlag]
  rw [List.filter_eq_self.mpr (fun i _=>by simp [relFlag])]
  exact range_release_perm h

theorem first_stop_release (h : Nat) (hp : 1<h) :
    relPrices h [1] true=[] ∧ (relPrices h [1] false).Perm (List.range (h+1)) := by
  have hn : h≠1 := by omega
  have ff : ∀ i, relFlag h [1] false i=true := by intro i; simp [relFlag,hn]
  have ft : ∀ i, relFlag h [1] true i=false := by intro i; simp [relFlag,hn]
  simp [relPrices,ff,ft,List.filter_eq_self,List.range_succ]
  rw [List.filter_eq_self.mpr (fun i _=>ff i),release_centers]
  have e := List.reverse_perm (List.range h)
  have x : 1+(h-1)=h := by omega
  rw [x]
  exact e.append_right [h]

#print axioms release_centers
#print axioms range_release_perm
#print axioms no_stop_release
#print axioms first_stop_release
theorem last_stop_centers (h : Nat) (hp : 1≤h) (ls : List Nat) (hl : h∈ls) :
    (((List.range' 1 h).filter (relFlag h ls true)).map (fun i=>h-i)).Perm (List.range' 1 (h-1)) ∧
    ((List.range' 1 h).filter (relFlag h ls false)).map (fun i=>h-i)=[0] := by
  have e : h=(h-1)+1 := by omega
  have range : List.range' 1 h=List.range' 1 (h-1)++[h] := by 
    calc
      _ = List.range' 1 ((h-1)+1) := congrArg (List.range' 1 ·) e
      _ = _ := by
        rw [List.range'_1_concat]
        have x : 1+(h-1)=h := by omega
        rw [x]
  have all : ∀ x∈List.range' 1 (h-1), x<h := by
    intro x hx
    rw [List.mem_range'] at hx
    omega
  have tr : List.filter (relFlag h ls true) (List.range' 1 (h-1))=List.range' 1 (h-1) := by
    apply List.filter_eq_self.mpr
    intro x hx
    simp [relFlag,hl,all x hx]
  have fa : List.filter (relFlag h ls false) (List.range' 1 (h-1))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp [relFlag,hl,all x hx]
  rw [range,List.filter_append,List.filter_append,tr,fa]
  simp [relFlag,hl]
  have rev : (List.range' 1 (h-1)).map (fun i=>h-i) = (List.range' 1 (h-1)).reverse := by
    rw [List.reverse_range',List.range'_eq_map_range,List.map_map]
    apply List.map_congr_left
    intro x hx
    simp [Function.comp_def]
    omega
  rw [rev]
  exact List.reverse_perm _

theorem last_stop_release (h : Nat) (hp : 1≤h) :
    (relPrices h [h] true).Perm (List.range' 1 (h-1)) ∧ relPrices h [h] false=[0,1] := by
  obtain ⟨t,f⟩ := last_stop_centers h hp [h] (by simp)
  simp only [relPrices]
  rw [f]
  simp [relFlag]
  exact t

theorem both_stop_release (h : Nat) (hp : 1<h) :
    (relPrices h [1,h] true).Perm (List.range' 1 h) ∧ relPrices h [1,h] false=[0,1] := by
  obtain ⟨t,f⟩ := last_stop_centers h (by omega) [1,h] (by simp)
  simp only [relPrices]
  rw [f]
  simp [relFlag,hp]
  have e : 1+(h-1)=h := by omega
  rw [e]
  have rr : List.range' 1 h=List.range' 1 (h-1)++[h] := by
    calc
      _ = List.range' 1 ((h-1)+1) := congrArg (List.range' 1 ·) (by omega)
      _ = _ := by rw [List.range'_1_concat]; simp [e]
  have tt := t.append_right [h]
  exact tt.trans (rr ▸ List.Perm.refl _)

#print axioms last_stop_centers
#print axioms last_stop_release
#print axioms both_stop_release
def lockLen (h : Nat) (r z : Pay) : Nat :=
  if z≠NONE then 2 else h+(if r≠NONE then 1 else 0)

def immediateReleases (h : Nat) (r z : Pay) : List Nat :=
  if z≠NONE then List.range' 1 (h-1+(if r≠NONE then 1 else 0)) else []

theorem pay_release_split (h : Nat) (r z : Pay) (hp : 1≤h) (hz : z≠NONE→1<h) :
    (relPrices h (payLayers h r z) true).Perm (immediateReleases h r z) ∧
    (relPrices h (payLayers h r z) false).Perm (List.range (lockLen h r z)) := by
  by_cases zr : z=NONE
  · by_cases rr : r=NONE
    · subst r z
      have p := no_stop_release h
      simpa [payLayers,Pay.on,immediateReleases,lockLen,p.1] using p.2
    · have eq : payLayers h r z=[1] := by simp [payLayers,Pay.on,zr,rr]
      rw [eq]
      by_cases one : h=1
      · subst h
        simp [relPrices,relFlag,immediateReleases,lockLen,zr,rr,List.range] <;> decide
      · have p := first_stop_release h (by omega)
        simp [immediateReleases,lockLen,zr,rr,p.1,p.2]
  · have hgt := hz zr
    by_cases rr : r=NONE
    · have eq : payLayers h r z=[h] := by simp [payLayers,Pay.on,zr,rr]
      rw [eq]
      obtain ⟨t,f⟩ := last_stop_release h hp
      simp [immediateReleases,lockLen,zr,rr,t,f,List.range] <;> decide
    · have eq : payLayers h r z=[1,h] := by simp [payLayers,Pay.on,zr,rr]
      rw [eq]
      obtain ⟨t,f⟩ := both_stop_release h hgt
      have e : h-1+1=h := by omega
      simp [immediateReleases,lockLen,zr,rr,e,t,f,List.range] <;> decide
#print axioms pay_release_split
def paidRest (v : Bins) (h : Nat) (r z : Pay) :=
    (v.after (payCounts r z)).shifted h

def codeImmediate (v : Bins) (h : Nat) (r z : Pay) : List Nat :=
  let u:=paidRest v h r z
  u.G++u.S++(if r=NONE ∧ z=NONE then [] else u.Y)++immediateReleases h r z

def codeLockedTail (v : Bins) (h : Nat) (r z : Pay) : List Nat :=
  if r=NONE ∧ z=NONE then (paidRest v h r z).Y else []

theorem code_rows (v : Bins) (h : Nat) (r z : Pay)
    (hp : 1≤h) (hz : z≠NONE→1<h) :
    (priceRow v h r z true).Perm (codeImmediate v h r z) ∧
    (priceRow v h r z false).Perm (List.range (lockLen h r z)++codeLockedTail v h r z) := by
  obtain ⟨a,b⟩ := pay_release_split h r z hp hz
  have x : (payLayers h r z=[] ↔ r=NONE ∧ z=NONE) := by simp [payLayers,Pay.on]
  by_cases hno : r=NONE ∧ z=NONE
  · have e := x.mpr hno
    have aa := a.append_left ((paidRest v h r z).G++(paidRest v h r z).S)
    have bb := (b.append_left (paidRest v h r z).Y).trans List.perm_append_comm
    exact ⟨by simpa [priceRow,Bins.row,Bins.side,Bins.turn,paidRest,codeImmediate,hno,e,List.append_assoc] using aa,
      by simpa [priceRow,Bins.row,Bins.side,Bins.turn,paidRest,codeLockedTail,hno,e] using bb⟩
  · have e : payLayers h r z≠[] := fun t=>hno (x.mp t)
    have aa := a.append_left ((paidRest v h r z).G++(paidRest v h r z).S++(paidRest v h r z).Y)
    exact ⟨by simpa [priceRow,Bins.row,Bins.side,Bins.turn,paidRest,codeImmediate,hno,e,List.append_assoc] using aa,
      by simpa [priceRow,Bins.row,Bins.side,Bins.turn,paidRest,codeLockedTail,hno,e] using b⟩

#print axioms code_rows
theorem bill_perm {xs ys : List Nat} (p : xs.Perm ys) (k : Nat) (cap : k≤ys.length) :
    bill xs k=bill ys k := by
  exact sorted_bill (nearest_order id xs) ((nearest_perm id xs).trans p) cap

theorem locked_bill_short (j L : Nat) (xs : List Nat)
    (low : ∀ x∈xs, L≤x) (cap : j≤L) :
    bill (List.range L++xs) j=(List.range j).sum := by
  let zz := nearest id xs
  have zp : zz.Perm xs := nearest_perm id xs
  have ord : (List.range L++zz).Pairwise (fun a b=>a≤b) := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_le_range,nearest_order id xs,?_⟩
    intro a ha b hb
    have ha' := List.mem_range.mp ha
    have hb' := low b (zp.mem_iff.mp hb)
    omega
  have c : j≤(List.range L++xs).length := by simp; omega
  have eq := sorted_bill ord (zp.append_left (List.range L)) c
  rw [List.take_append_of_le_length (by simp; omega),List.take_range,Nat.min_eq_left cap] at eq
  simpa [weight] using eq.symm

theorem locked_bill_long (L v : Nat) (xs : List Nat)
    (low : ∀ x∈xs, L≤x) (cap : v≤xs.length) :
    bill (List.range L++xs) (L+v)=(List.range L).sum+bill xs v := by
  let zz := nearest id xs
  have zp : zz.Perm xs := nearest_perm id xs
  have ord : (List.range L++zz).Pairwise (fun a b=>a≤b) := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_le_range,nearest_order id xs,?_⟩
    intro a ha b hb
    have ha' := List.mem_range.mp ha
    have hb' := low b (zp.mem_iff.mp hb)
    omega
  have c : L+v≤(List.range L++xs).length := by simp; omega
  have eq := sorted_bill ord (zp.append_left (List.range L)) c
  have e : (List.range L).length=L := by simp
  have ee := List.take_append (l₁:=List.range L) (l₂:=zz) v
  rw [e] at ee
  rw [ee,weight_append] at eq
  simpa [e,weight,bill,zz] using eq.symm

theorem code_locked_low (v : Bins) (h : Nat) (r z : Pay)
    (hp : 1≤h) (lo : ∀ x∈v.Y, 0<x) :
    ∀ x∈codeLockedTail v h r z, lockLen h r z≤x := by
  intro x hx
  by_cases no : r=NONE ∧ z=NONE
  · obtain ⟨rr,zz⟩ := no
    subst r z
    simp [codeLockedTail,lockLen,paidRest,Bins.after,Bins.shifted,payCounts,Pay.hit] at hx ⊢
    obtain ⟨y,hy,eq⟩ := hx
    have yy := lo y hy
    omega
  · simp [codeLockedTail,no] at hx

theorem lock_triangle (n : Nat) :
    (List.range n).sum+n=n*(n+1)/2 := by
  have e : 2*((List.range n).sum+n)=n*(n+1) := by
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ]
      have q : (List.range m++[m]).sum=(List.range m).sum+m := by
        simpa [weight] using (weight_append id (List.range m) [m])
      rw [q]
      simp [Nat.succ_mul,Nat.mul_succ] at *
      omega
  omega

#print axioms bill_perm
#print axioms locked_bill_short
#print axioms locked_bill_long
#print axioms code_locked_low
#print axioms lock_triangle
def codeBase (v : Bins) (h base : Nat) (r z : Pay) (a : Nat) : Int :=
   (base:Int)+((v.shifted h).prefixSum (payCounts r z):Int)+prepU h r+prepS z+
   bill (codeImmediate v h r z) a+a+payFront r z

theorem code_admissible (v : Bins) (h : Nat) (r z : Pay) (a l : Nat)
    (hp : 1≤h) (hz : z≠NONE→1<h) :
    admissible v h r z a l ↔
      v.fits (payCounts r z) ∧ a≤(codeImmediate v h r z).length ∧
      l≤lockLen h r z+(codeLockedTail v h r z).length := by
  obtain ⟨p,q⟩ := code_rows v h r z hp hz
  have eq := q.length_eq
  simp at eq
  simp [admissible,p.length_eq,eq]

theorem code_entry_short (v : Bins) (h base : Nat) (r z : Pay) (a l : Nat)
    (hp : 1≤h) (hz : z≠NONE→1<h)
    (adm : admissible v h r z a l)
    (low : ∀ x∈v.G, 0<x) (los : ∀ x∈v.S, 0<x) (loy : ∀ x∈v.Y, 0<x)
    (cap : l≤lockLen h r z) :
    (entryPrice v h base r z a l:Int)=codeBase v h base r z a+(l*(l+1)/2:Nat) := by
  obtain ⟨p,q⟩ := code_rows v h r z hp hz
  obtain ⟨fit,ca,cl⟩ := (code_admissible v h r z a l hp hz).mp adm
  rw [pay_entry_price v h base r z a l hp fit low los loy,bill_perm p a ca,
    bill_perm q l (by simpa using cl),locked_bill_short l _ _
      (code_locked_low v h r z hp loy) cap]
  unfold codeBase
  have eq := lock_triangle l
  omega

theorem code_entry_long (v : Bins) (h base : Nat) (r z : Pay) (a j : Nat)
    (hp : 1≤h) (hz : z≠NONE→1<h)
    (adm : admissible v h r z a (lockLen h r z+j))
    (low : ∀ x∈v.G, 0<x) (los : ∀ x∈v.S, 0<x) (loy : ∀ x∈v.Y, 0<x) :
    (entryPrice v h base r z a (lockLen h r z+j):Int)=codeBase v h base r z a+
    (lockLen h r z*(lockLen h r z+1)/2:Nat)+j+bill (codeLockedTail v h r z) j := by
  obtain ⟨p,q⟩ := code_rows v h r z hp hz
  obtain ⟨fit,ca,cl⟩ := (code_admissible v h r z a (lockLen h r z+j) hp hz).mp adm
  rw [pay_entry_price v h base r z a _ hp fit low los loy,bill_perm p a ca,
    bill_perm q _ (by simpa using cl),locked_bill_long _ j _
      (code_locked_low v h r z hp loy) (by omega)]
  unfold codeBase
  have eq := lock_triangle (lockLen h r z)
  omega

#print axioms code_admissible
#print axioms code_entry_short
#print axioms code_entry_long
theorem fork_positive {T : RootedTree} {s y h m g base : Nat} {A : Holes} {need : Bool}
    (f : ArithmeticFork T s A need y h m g base)
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    let v := forkDepths T A y s h m g
    (∀ x∈v.G, 0<x) ∧ (∀ x∈v.S, 0<x) ∧ (∀ x∈v.Y, 0<x) := by
  obtain ⟨d,H,p,e,pos,_,ch⟩ := f.entry vs ns
  obtain ⟨ax,vh,_⟩ := e.axis vs ns va ha
  have inv := e.indexed vs ns va ha pos ch
  have one := ax.first_axis pos
  refine ⟨?_,?_,?_⟩
  · intro x hx
    simp only [forkDepths,depths] at hx
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp hx
    have mem := inv.peer.mem u |>.mp um
    exact dist_pos one.vs (vh u mem.1) (Ne.symm mem.2.off)
  · intro x hx
    simp only [forkDepths,depths] at hx
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp hx
    have mem := inv.other.mem u |>.mp um
    have ne := mem.2.2.off
    rw [ax.top] at ne
    exact dist_pos vs (vh u mem.1) ne.symm
  · intro x hx
    have row := (fork_depths ch one s h).2.2
    rw [row] at hx
    simp at hx
    rcases hx with e|⟨_,_,e⟩ <;> omega

#print axioms fork_positive
def codeLockFee (v : Bins) (h : Nat) (r z : Pay) (l : Nat) : Nat :=
  let L := lockLen h r z
  if l≤L then l*(l+1)/2 else
    L*(L+1)/2 + (l-L) + bill (codeLockedTail v h r z) (l-L)

def CodeOffer (T : RootedTree) (s : Nat) (A : Holes) (t : EntryState) (p : Nat) : Prop :=
  (t.need=false ∧ t.a=0 ∧ t.b=0 ∧ t.l≤(rearPoints T s A).length ∧
    p=DirectCodePrice T s A t.l) ∨
  ∃ y h m g base r z,
    ArithmeticFork T s A t.need y h m g base ∧
    allowed T y h r z ∧ t.b= -(payFront r z:Int) ∧
    let v := forkDepths T A y s h m g
    v.fits (payCounts r z) ∧ t.a≤(codeImmediate v h r z).length ∧
    t.l≤lockLen h r z+(codeLockedTail v h r z).length ∧
    (p:Int)=codeBase v h base r z t.a+codeLockFee v h r z t.l

theorem code_fork_fee {T : RootedTree} {s y h m g base : Nat} {A : Holes}
    {need : Bool} (f : ArithmeticFork T s A need y h m g base)
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    {r z : Pay} (ok : allowed T y h r z) {a l : Nat}
    (adm : admissible (forkDepths T A y s h m g) h r z a l) :
    let v := forkDepths T A y s h m g
    (entryPrice v h base r z a l:Int)=codeBase v h base r z a+codeLockFee v h r z l := by
  obtain ⟨d,H,p,e,pos,_,ch⟩ := f.entry vs ns
  obtain ⟨low,los,loy⟩ := fork_positive f vs ns va ha
  have hz : z≠NONE→1<h := fun h=> (ok.2.1 h).1
  let v := forkDepths T A y s h m g
  change (entryPrice v h base r z a l:Int)=codeBase v h base r z a+codeLockFee v h r z l
  dsimp only [codeLockFee]
  split
  · exact code_entry_short v h base r z a l (by omega) hz adm low los loy (by assumption)
  · have he : lockLen h r z+(l-lockLen h r z)=l := by omega
    have adm' : admissible v h r z a (lockLen h r z+(l-lockLen h r z)) := he.symm ▸ adm
    have eq := code_entry_long v h base r z a (l-lockLen h r z) (by omega) hz adm' low los loy
    rw [he] at eq
    simpa [Int.add_assoc] using eq

theorem code_offer_iff {T : RootedTree} {s : Nat} {A : Holes} {t : EntryState} {p : Nat}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    CodeOffer T s A t p ↔ ArithmeticOffer T s A t p := by
  constructor
  · intro offer
    rcases offer with ⟨need,a,b,c,eq⟩ | ⟨y,h,m,g,base,r,z,f,ok,b,fit,ca,cl,eq⟩
    · exact Or.inl ⟨need,a,b,c,eq.trans (direct_code_price T s A t.l c)⟩
    · obtain ⟨_,_,_,_,pos,_,_⟩ := f.entry vs ns
      have hz : z≠NONE→1<h := fun h=> (ok.2.1 h).1
      have adm := (code_admissible (forkDepths T A y s h m g) h r z t.a t.l (by omega) hz).mpr ⟨fit,ca,cl⟩
      have fee := code_fork_fee f vs ns va ha ok adm
      exact Or.inr ⟨y,h,m,g,base,r,z,f,ok,b,adm,by dsimp at fee; omega⟩
  · intro offer
    rcases offer with ⟨need,a,b,c,eq⟩ | ⟨y,h,m,g,base,r,z,f,ok,b,adm,eq⟩
    · exact Or.inl ⟨need,a,b,c,eq.trans (direct_code_price T s A t.l c).symm⟩
    · obtain ⟨_,_,_,_,pos,_,_⟩ := f.entry vs ns
      have hz : z≠NONE→1<h := fun h=> (ok.2.1 h).1
      obtain ⟨fit,ca,cl⟩ := (code_admissible (forkDepths T A y s h m g) h r z t.a t.l (by omega) hz).mp adm
      have fee := code_fork_fee f vs ns va ha ok adm
      exact Or.inr ⟨y,h,m,g,base,r,z,f,ok,b,fit,ca,cl,by dsimp at fee; omega⟩

def CodeBudget (T : RootedTree) (W : World) (B : Nat) := 
    ∃ (t : EntryState) (p f : Nat),
      CodeOffer T W.robot W.holes t p ∧
      (∃ n≤(f:Int), GreedyRun (initial t) (Scan.rows T W.robot W.holes) n) ∧
      p+f+T.dep W.robot≤B

theorem code_budget_iff {T : RootedTree} {W : World}
    (vs : T.valid W.robot) (ns : W.robot≠T.root) (va : ValidHoles T.cutTree W.holes)
    (ha : W.holes W.robot=true) (B : Nat) : CodeBudget T W B ↔ AFBudget T W B := by
  unfold CodeBudget AFBudget
  simp only [code_offer_iff vs ns va ha]

#print axioms code_fork_fee
#print axioms code_offer_iff
#print axioms code_budget_iff
end P2775Temporal.AFBridge
