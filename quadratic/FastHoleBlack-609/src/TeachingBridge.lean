import TeachingPrice
namespace TeachingBridge
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan
open TeachingPrice

def asState (v:Row):State:=⟨v.x+v.b-v.l,v.l,v.b⟩
def chosenCenter (p:Pick):Int:=min 1 (p.y:Int)
def chosenSide (p:Pick):Nat:=if p.y=2 then 1 else 0
def selectedCenter (v:Row) (p:Pick):Row:=shift v (chosenCenter p) 0
def centerStep (v:Row) (r:Layer):Row:=whiteStep v (!r.realHole)
def sideFee (r:Layer) (p:Pick):Int:=(r.side.take p.m).sum
def layerAfter (v:Row) (r:Layer) (p:Pick):Row:=
  let w:=centerStep v r
  if p.stop=1 then selectedCenter (park w p.m (sideFee r p) (chosenSide p)) p
  else selectedCenter (pickSide w p.m (sideFee r p)) p

theorem center_count (p:Pick) (hp:p.y≤2):chosenCenter p+(chosenSide p:Int)=p.y:=by
  unfold chosenCenter chosenSide
  simp only [Int.min_def];split <;> split <;> omega

theorem choose_shift (v:Row) (k:Int):
    asState (shift v k 0)={asState v with l:=v.l+k}:=by
  simp [asState,shift]
  omega

theorem step_state (v:Row) (r:Layer):
  let a:=(asState v).a
  let B:=v.b+1-(r.realHole.toNat:Int)
  let t:=if 0<a∧0<B then (1:Int) else 0
  asState (centerStep v r)=⟨a-t,v.l,B-t⟩:=by
  cases h:r.realHole <;> simp [centerStep,whiteStep,asState,h] <;>
    (repeat' first | omega | split)

theorem side_state (v:Row) (i:Nat) (c:Int):
    asState (pickSide v i c)=
    ⟨(asState v).a+max 0 ((i:Int)-v.b),v.l,max 0 (v.b-i)⟩:=by
  simp [asState,pickSide,Int.max_def]
  repeat' first | omega | split

theorem park_state (v:Row) (i:Nat) (c:Int) (y:Nat):
    let w:=asState (pickSide v i c)
    let t:=if 0<w.a then (1:Int) else 0
    asState (park v i c y)=⟨w.a+v.l-t,y,w.b+1-t⟩:=by
  simp only [park,asState,pickSide]
  repeat' first | omega | split
  all_goals congr 1 <;> omega

theorem rebate_equiv (a b g i:Int)
    (ha:0≤a) (_hb:0≤b) (_hg:0≤g∧g≤1) (_hi:0≤i):
    let B:=b+1-g
    let z:=if 0<a∧0<B then (1:Int) else 0
    let used:=min a (2-(if 0<i∧b<g+i then 1 else 0))
    (0<i∧(a-z=0∨i>B-z))↔0<i∧used<2:=by
  dsimp only
  simp only [Int.min_def]
  repeat' first | omega | split

theorem ordinary_state_algebra (a b g i:Int)
    (ha:0≤a) (hb:0≤b) (hg:0≤g∧g≤1) (hi:0≤i):
    let B:=b+1-g
    let z:=if 0<a∧0<B then (1:Int) else 0
    let A:=a-z+max 0 (i-(B-z))
    let D:=max 0 (B-z-i)
    let used:=min a 1
    let bal:=g+i-1+used-b
    A=a-used+max 0 bal ∧ D=max 0 (-bal):=by
  dsimp only
  simp only [Int.min_def,Int.max_def]
  repeat' first | omega | split

theorem parking_state_algebra (a b g i:Int)
    (ha:0≤a) (hb:0≤b) (hg:0≤g∧g≤1) (hi:0≤i):
    let B:=b+1-g
    let z:=if 0<a∧0<B then (1:Int) else 0
    let A:=a-z+max 0 (i-(B-z))
    let D:=max 0 (B-z-i)
    let t:=if 0<A then (1:Int) else 0
    let used:=min a (2-(if 0<i∧b<g+i then 1 else 0))
    let bal:=g+i-2+used-b
    A-t=a-used+max 0 bal ∧ D+1-t=max 0 (-bal):=by
  dsimp only
  simp only [Int.min_def,Int.max_def]
  repeat' first | omega | split

#print axioms center_count
#print axioms step_state
#print axioms side_state
#print axioms park_state
#print axioms rebate_equiv
#print axioms ordinary_state_algebra
#print axioms parking_state_algebra
end TeachingBridge
