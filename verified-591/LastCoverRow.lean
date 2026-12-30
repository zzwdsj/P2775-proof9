import LastCoverTrace
namespace P2775Temporal.Scan.FinalIntegration.LastCover
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

abbrev Eval (α : Type) := List Obs × Option α
def before {α} (xs : List Obs) (v : Eval α) : Eval α := (xs++v.1,v.2)
def thenDo {α β} (q : Eval α) (f : α → Eval β) : Eval β :=
  match q.2 with
  | none => (q.1,none)
  | some z => before q.1 (f z)
@[simp] theorem then_value {α β} (q : Eval α) (f : α → Eval β) :
    (thenDo q f).2=q.2.bind (fun z => (f z).2) := by
  unfold thenDo; cases q.2 <;> rfl
@[simp] theorem before_value {α} (l : List Obs) (v : Eval α) :
    (before l v).2=v.2 := rfl

def check (i : Fin 429) (xs : List Int) (p : Bool) : Obs := ⟨i,.guard p,xs⟩

-- Re-test pos<sz/h<sz at the exit, and re-read the slot only on a hit.
def seekSrc (site after : Fin 429) (v : Phys.Mem) (a : Nat) :
    Nat → Nat → Eval (Option Label)
  | i,0 => ([check site [i,i] false,check after [i,i] false],some none)
  | i,n+1 =>
    before [check site [i,i+n+1] true] <|
    if i<9 then
      thenDo ([],v i) fun y =>
        before [⟨site,.fetch,[i,y.1]⟩,check site [y.1,a] (decide (y.1<a))] <|
        if y.1<a then before [⟨site,.step,[i,i+1]⟩] (seekSrc site after v a (i+1) n)
        else ([check after [i,i+n+1] true,⟨after,.fetch,[i,if after=61 then y.2 else y.1]⟩],
          some (some y))
    else ([],none)

@[simp] theorem seek_value (site after) (v : Phys.Mem) (a i n : Nat) :
    (seekSrc site after v a i n).2=seek v a i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [seekSrc,seek,before_value]
    split
    · simp only [then_value,before_value,apply_ite Prod.snd,ih]
      <;> rfl
    · rfl

def middle (i : Fin 429) (k : Nat) (z : Label) : List Obs :=
  [check i [z.1,2] (decide (2≤z.1))] ++
  if 2≤z.1 then [⟨i,.arithmetic,[k,z.1,(k:Int)-z.1]⟩,
    check i [(k:Int)-z.1,3] (decide (3≤k-z.1))] else []

def costly (i : Fin 429) (k m : Nat) (z : Label) : List Obs :=
  middle i k z ++ if 2≤z.1 ∧ 3≤k-z.1 then
    [⟨i,.arithmetic,[m,4,m+4]⟩,check i [z.2,m+4] (decide (m+4≤z.2))] else []

def discardTests (k m : Nat) (x z : Label) : List Obs :=
  [check 75 [z.1,x.1] (decide (z.1≤x.1))] ++
  (if z.1≤x.1 then [check 75 [z.2,x.2] (decide (x.2≤z.2))] else []) ++
  if z.1≤x.1 ∧ x.2≤z.2 then [⟨75,.jump,[]⟩] else
    costly 76 k m z ++ if expensive k m z then [⟨76,.jump,[]⟩] else []

-- p0 is the running p2. The continuation returns the additional count.
def packSrc (k m : Nat) (x : Label) :
    Nat → Nat → Nat → Nat → Phys.Mem → Eval (Phys.Mem × Nat × Nat)
  | 0,i,j,_,v => ([check 73 [i,i] false],some (v,j,0))
  | n+1,i,j,p0,v =>
    before [check 73 [i,i+n+1] true] <|
    if i<9 then thenDo ([],v i) fun z =>
      before (⟨74,.fetch,[i,z.1,z.2]⟩::discardTests k m x z) <|
      if eraseBy k m x z then
        before [⟨73,.step,[i,i+1]⟩] (packSrc k m x n (i+1) j p0 v)
      else if j<9 then
        let inc := (decide (z.1<x.1)).toNat
        before [check 77 [z.1,x.1] (decide (z.1<x.1)),⟨77,.arithmetic,[p0,inc,p0+inc]⟩,
          ⟨78,.store,[j,z.1,z.2]⟩,⟨78,.step,[j,j+1]⟩,⟨73,.step,[i,i+1]⟩] <|
        thenDo (packSrc k m x n (i+1) (j+1) (p0+inc) (put v j z)) fun (w,b,p) =>
          ([],some (w,b,p+inc))
      else ([],none)
    else ([],none)

@[simp] theorem pack_value (k m : Nat) (x : Label) (n i j p0 : Nat) (v : Phys.Mem) :
    (packSrc k m x n i j p0 v).2=compact k m x n i j v := by
  induction n generalizing i j p0 v with
  | zero => rfl
  | succ n ih =>
    rw [packSrc,compact,before_value]
    split
    · simp only [then_value,before_value,apply_ite Prod.snd,ih]
      <;> rfl
    · rfl

def shiftSrc (v : Phys.Mem) (p : Nat) : Nat → Nat → Eval Phys.Mem
  | _,0 => ([],some v)
  | i,n+1 => thenDo (shiftSrc v p (i+1) n) fun w =>
    before [check 81 [i+1,p] (decide (i+1>p))] <|
    if i+1<9 then thenDo ([],w i) fun z =>
      ([⟨81,.fetch,[i+1,i,z.1,z.2]⟩,⟨81,.store,[i+1,z.1,z.2]⟩,⟨81,.step,[i+1,i]⟩],
       some (put w (i+1) z))
    else ([],none)

@[simp] theorem shift_value (v : Phys.Mem) (p i n : Nat) :
    (shiftSrc v p i n).2=Phys.shift v i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [shiftSrc,Phys.shift]
    simp only [then_value,before_value,apply_ite Prod.snd,ih]
    <;> rfl

def insertSrc (v : Phys.Mem) (j p : Nat) (x : Label) : Eval Phys.Mem :=
  before [check 80 [j,9] (decide (j<9))] <|
  if j<9 && p≤j then
    before [⟨81,.store,[j]⟩] <| thenDo (shiftSrc v p p (j-p)) fun w =>
      ([check 81 [p,p] false,⟨82,.store,[p,x.1,x.2]⟩,⟨83,.store,[j,j+1]⟩],some (put w p x))
  else ([],none)

@[simp] theorem insert_value (v : Phys.Mem) (j p : Nat) (x : Label) :
    (insertSrc v j p x).2=insertAt v j p x := by
  unfold insertSrc insertAt
  rw [before_value]; split
  · rw [before_value,then_value,shift_value]; rfl
  · rfl

def rowSrc (r : Row) (k : Nat) (x : Label) : Eval Row :=
  before [⟨59,.store,[0]⟩] <|
  thenDo (seekSrc 60 61 r.v x.1 0 r.sz) fun pos =>
  before (match pos with
    | none => []
    | some z => [check 61 [z.2,x.2] (decide (z.2≤x.2))]) <|
  if rejectHit x pos then ([⟨61,.jump,[]⟩],some r) else
  before (middle 62 k x ++ [⟨62,.store,[cppMin k x none]⟩,⟨63,.store,[0]⟩]) <|
  thenDo (seekSrc 64 65 r.v 2 0 r.sz) fun hit =>
  let m := cppMin k x hit
  let more : List Obs := match hit with
    | none => []
    | some z => [⟨65,.arithmetic,[k,z.1,(k:Int)-z.1]⟩,
        check 65 [(k:Int)-z.1,3] (decide (3≤k-z.1))] ++
        if 3≤k-z.1 then [⟨65,.fetch,[z.2]⟩,⟨65,.store,[cppMin k x none,z.2,m]⟩] else []
  before (more ++ costly 66 k m x) <|
  if expensive k m x then ([⟨70,.jump,[]⟩],some r) else
  before [⟨72,.store,[0,0]⟩,⟨73,.store,[0]⟩] <|
  thenDo (packSrc k m x r.sz 0 0 0 r.v) fun (v,j,p) =>
    thenDo (insertSrc v j p x) fun w => ([],some ⟨j+1,w⟩)

theorem row_value (r : Row) (k : Nat) (x : Label) :
    (rowSrc r k x).2=Phys.add r k x := by
  unfold rowSrc Phys.add
  simp only [before_value,then_value,seek_value,apply_ite Prod.snd,pack_value,insert_value]
  <;> rfl

#print axioms then_value
#print axioms before_value
#print axioms seek_value
#print axioms pack_value
#print axioms shift_value
#print axioms insert_value
#print axioms row_value
end P2775Temporal.Scan.FinalIntegration.LastCover
