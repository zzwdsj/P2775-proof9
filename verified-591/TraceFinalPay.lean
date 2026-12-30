import TraceFinalGrid
namespace P2775Temporal.Scan.TraceFinal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

open Pay

def adjust (site : String) (free occ : List Nat) (m cost : Nat) : Run (Nat × List Nat) :=
  let out := (free.length:Int)-m
  let es : Log := [.calc "count-m" [free.length,m,out],.test "out>=0" (decide (0≤out))]
  if 0≤out then
    let xs := free.take out.toNat
    let v := free.drop out.toNat
    (es ++ accLog (site++".free") false xs 0 cost 0 ++ [.vector site (.make v.length)],
      sumFrom xs cost,v)
  else
    let xs := occ.take (-out).toNat
    let v := free++xs
    (es ++ [.vector "adjust.v" (.make free.length)] ++
      accLog (site++".occ") true xs 0 cost free.length ++ [.sort site v (ordered v)],
      sumFrom xs cost,ordered v)

theorem adjust_val (site : String) (f o : List Nat) (m c : Nat) :
    (adjust site f o m c).2=(c+(cppAdjust f o m).1,(cppAdjust f o m).2) := by
  unfold adjust cppAdjust
  dsimp only
  split <;> simp only [sum_eq]
#print axioms adjust_val

theorem adjust_reads (f o : List Nat) (m : Nat) (cap : m≤f.length+o.length) :
    let out := (f.length:Int)-m
    out.toNat≤f.length ∧ (-out).toNat≤o.length ∧ (cppAdjust f o m).2.length=m := by
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  rw [cppAdjust]
  dsimp only
  split
  · simp only [List.length_drop]; omega
  · have e (l : List Nat) : (ordered l).length=l.length := (nearest_perm id l).length_eq
    simp only [e,List.length_append,List.length_take]; omega
#print axioms adjust_reads

def both (b : Vectors) (m g cost : Nat) : Run (Nat × List Nat × List Nat) :=
  let y := adjust "yy" b.yf b.yo (m-1) cost
  let bump := (List.range y.2.2.length).flatMap fun i =>
    let v := y.2.2[i]?.getD 0
    [Op.read "yy" i v,.write "yy" i (v+1)]
  let p := adjust "gg" b.gf b.go g y.2.1
  (y.1++bump++[.test "++x" false,.vector "yy.insert.begin" (.push y.2.2.length)]++p.1,
    p.2.1,p.2.2,1::y.2.2.map (·+1))

theorem both_val (b : Vectors) (m g cost : Nat) :
    (both b m g cost).2=(cost+(b.adjust m g).1,(b.adjust m g).2) := by
  simp only [both,adjust_val,Vectors.adjust,Prod.mk.injEq]
  exact ⟨by omega,trivial⟩
#print axioms both_val

def indexPay : Pay → Nat
  | G => 0 | S => 1 | F => 2 | Y => 3 | NONE => 4

def uTable (d : Nat) : List Int := [-1,d+1,d+1,3,0]
def sTable (d : Nat) : List Int := [d+1,-1,1,d+1,0]

theorem pay_reads (d : Nat) (r z : Pay) :
    (uTable d)[indexPay r]?=some (payU d r) ∧
    (sTable d)[indexPay z]?=some (payS d z) := by
  constructor
  · cases r <;> rfl
  · cases z <;> rfl
#print axioms pay_reads

def price (v : Bins) (d base : Nat) (r z : Pay) : Run Int :=
  let k := payCounts r z
  let w := (if r=NONE then 0 else 1)+(if z=NONE then 0 else 1)
  let a := base+2*w
  let g := v.G.take k.cg
  let s := v.S.take k.cs
  let y := v.Y.take k.cy
  let b := sumFrom g a
  let c := sumFrom s b
  let p := sumFrom y c
  let u := (uTable d)[indexPay r]?.getD 0
  let t := (sTable d)[indexPay z]?.getD 0
  let q := (p:Int)+(u+t)
  ([.calc "cost+2*count" [base,w,2*w,a]] ++ accLog "gg" false g 0 a 0 ++
    accLog "ss" false s 0 b 0 ++ accLog "yy" false y 0 c 0 ++
    [.calc "payU" (uTable d),.calc "payS" (sTable d),
     .calc "price+=(payU[r]+payS[z])" [indexPay r,indexPay z,u,t,u+t,p,q]],q)

theorem price_val (v : Bins) (d base : Nat) (r z : Pay) :
    (price v d base r z).2=cppParking v d base r z := by
  obtain ⟨u,s⟩ := pay_reads d r z
  simp only [price,sum_eq,u,s,Option.getD_some,cppParking,Bins.prefixSum,Int.natCast_add,
    Int.natCast_mul]
  split <;> split <;> simp <;> omega
#print axioms price_val

local instance (p q d : Nat) (r z : Pay) : Decidable (cppAllowed p q d r z) := by
  unfold cppAllowed; infer_instance
local instance (v : Bins) (k : P2775Temporal.Counts) : Decidable (v.fits k) := by
  unfold Bins.fits; infer_instance

def allowedTest (p q d : Nat) (r z : Pay) : Run Bool :=
  let a : Log := [.pair r z,.test "r!=NONE" (decide (r≠NONE))] ++
    if r≠NONE then [.test "peer.empty" (decide (p=0))] else []
  if r≠NONE ∧ p=0 then (a,false) else
  let b := a ++ [.test "z!=NONE" (decide (z≠NONE))] ++
    if z≠NONE then [.test "!d" (decide (d=0))] ++
      (if d=0 then [] else [.test "other.empty" (decide (q=0))]) else []
  if z≠NONE ∧ (d=0 ∨ q=0) then (b,false) else
  let c := b ++ [.test "r==Y" (decide (r=Y))] ++
    if r=Y then [.test "!d" (decide (d=0))] else []
  if r=Y ∧ d=0 then (c,false) else
    (c ++ [.test "z==Y" (decide (z=Y))] ++
      (if z=Y then [.test "r==NONE" (decide (r=NONE))] else []),decide (z=Y → r≠NONE))

theorem allowed_val (p q d : Nat) (r z : Pay) :
    (allowedTest p q d r z).2=true ↔ cppAllowed p q d r z := by
  simp only [allowedTest,cppAllowed]
  split
  · rename_i h; exact iff_of_false (by simp) (fun f => by have := f.1 h.1; omega)
  rename_i hp
  split
  · rename_i h; exact iff_of_false (by simp) (fun f => by have := f.2.1 h.1; omega)
  rename_i hq
  split
  · rename_i h; exact iff_of_false (by simp) (fun f => by have := f.2.2.1 h.1; omega)
  rename_i hd
  simp only [decide_eq_true_eq]
  exact ⟨fun h => ⟨fun e => by have : p≠0 := fun a => hp ⟨e,a⟩; omega,
    fun e => by have : ¬(d=0 ∨ q=0) := fun a => hq ⟨e,a⟩; omega,
    fun e => by have : d≠0 := fun a => hd ⟨e,a⟩; omega,h⟩,fun h => h.2.2.2⟩
#print axioms allowed_val

def fitsTest (v : Bins) (r z : Pay) : Run Bool :=
  let k := payCounts r z
  let a : Log := [.calc "cg cs cy c" [k.cg,k.cs,k.cy,payFront r z],
    .test "cg>len(gg)" (decide (k.cg>v.G.length))]
  if k.cg>v.G.length then (a,false) else
  let b := a++[.test "cs>len(ss)" (decide (k.cs>v.S.length))]
  if k.cs>v.S.length then (b,false) else
    (b++[.test "cy>len(yy)" (decide (k.cy>v.Y.length))],decide (k.cy≤v.Y.length))

theorem fits_val (v : Bins) (r z : Pay) :
    (fitsTest v r z).2=true ↔ v.fits (payCounts r z) := by
  by_cases h : (payCounts r z).cg>v.G.length <;>
    by_cases e : (payCounts r z).cs>v.S.length <;> simp [fitsTest,Bins.fits,h,e] <;> omega
#print axioms fits_val

def route (v : Bins) (d : Nat) (r z : Pay) : List (Bool × Nat) :=
  let k := payCounts r z
  let f := decide (z≠NONE)
  ((v.G.drop k.cg).map fun x => (true,x+d)) ++
  ((v.S.drop k.cs).map fun x => (true,x)) ++
  ((v.Y.drop k.cy).map fun x => (decide (r≠NONE ∨ z≠NONE),x+d)) ++ [(false,0)] ++
  ((List.range' 1 d).map fun i => (f,i)) ++
  (if r=NONE then [] else [(f,d+1)]) ++ (if z=NONE then [] else [(false,1)])

def routeOps : List (Bool × Nat) → Nat → Nat → Log
  | [],_,_ => []
  | (f,x)::xs,i,j =>
    if f then [.calc "ready.value" [x],.vector "ready" (.push i)] ++ routeOps xs (i+1) j
    else [.calc "locked.value" [x],.vector "locked" (.push j)] ++ routeOps xs i (j+1)

def selectRow (f : Bool) (xs : List (Bool × Nat)) :=
  xs.filterMap fun x => if x.1=f then some x.2 else none

theorem routed (v : Bins) (d : Nat) (r z : Pay) (f : Bool) :
    selectRow f (route v d r z)=cppRow v d r z f := by
  have tag (l : List Nat) (b : Bool) (g : Nat → Nat) :
      selectRow f (l.map fun x => (b,g x))=if b=f then l.map g else [] := by
    by_cases e : b=f <;> induction l <;> simp_all [selectRow]
  have app (xs ys : List (Bool × Nat)) :
      selectRow f (xs++ys)=selectRow f xs++selectRow f ys := List.filterMap_append
  simp only [route,app,tag]
  by_cases hr : r=NONE <;> by_cases hz : z=NONE <;> cases f <;>
    simp [cppRow,pushed,chooseRow,hr,hz,selectRow,List.filterMap_map,Function.comp_def,
      List.append_assoc]

#print axioms routed

def payment (a : ForwardTables) (M B p q d base : Nat) (v : Bins) (r z : Pay)
    (need : Bool) (es : Log) : Code :=
  let g := allowedTest p q d r z
  notes g.1 ++ if g.2 then
    let k := fitsTest v r z
    notes k.1 ++ if k.2 then
      let t := price v d base r z
      notes t.1 ++ grid ⟨cppRow v d r z true,cppRow v d r z false,t.2.toNat,
        payFront r z,need⟩ a M B es (routeOps (route v d r z) 0 0)
    else []
  else []

theorem payment_val (a : ForwardTables) (M B p q d base : Nat) (v : Bins)
    (r z : Pay) (need : Bool) (es : Log) :
    commits (payment a M B p q d base v r z need es)=
      if cppAllowed p q d r z ∧ v.fits (payCounts r z) then
        (paymentGrid v d base r z need).atLoop a M B else [] := by
  simp only [payment,commits_app,notes_nil,List.nil_append,allowed_val,fits_val]
  by_cases h : cppAllowed p q d r z <;> by_cases k : v.fits (payCounts r z) <;>
    simp [h,k,commits_app,notes_nil,grid_val,price_val,paymentGrid] <;> rfl
#print axioms payment_val

end P2775Temporal.Scan.TraceFinal
