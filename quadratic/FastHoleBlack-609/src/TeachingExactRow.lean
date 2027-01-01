import TeachingBridge
namespace TeachingExactRow
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan
open TeachingPrice TeachingBridge
set_option maxHeartbeats 1000000

theorem layer_state_exact (v:Row) (r:Layer) (p:Pick)
    (leg:LegalAF r (asState v) p (greedy r (asState v) p)):
    asState (layerAfter v r p)=AFBridge.out r (asState v) p (greedy r (asState v) p):=by
  let g:Int:=r.realHole.toNat
  let a:=(asState v).a
  let b:=v.b
  let l:=v.l
  let B:=b+1-g
  let z:Int:=if 0<a∧0<B then 1 else 0
  have ha:0≤a:=leg.valid.1
  have hb:0≤b:=leg.valid.2.2
  have hg:0≤g∧g≤1:=by cases hr:r.realHole <;> simp [g,hr]
  have hi:0≤(p.m:Int):=by omega
  have ys:p.y≤2:=by have h1:=leg.release;have h2:=leg.bit;omega
  have rc:=center_count p ys
  have s:asState (centerStep v r)=⟨a-z,l,B-z⟩:=step_state v r
  have el:(centerStep v r).l=l:=congrArg State.l s
  have eb:(centerStep v r).b=B-z:=congrArg State.b s
  by_cases stop:p.stop=1
  · have h:=parking_state_algebra a b g p.m ha hb hg hi
    change (a-z+max 0 ((p.m:Int)-(B-z)))-
        (if 0<a-z+max 0 ((p.m:Int)-(B-z)) then 1 else 0)
        =a-min a (2-(if 0<(p.m:Int)∧b<g+p.m then 1 else 0))+
          max 0 (g+p.m-2+min a (2-(if 0<(p.m:Int)∧b<g+p.m then 1 else 0))-b) ∧
      max 0 (B-z-p.m)+1-(if 0<a-z+max 0 ((p.m:Int)-(B-z)) then 1 else 0)=
        max 0 (-(g+p.m-2+min a (2-(if 0<(p.m:Int)∧b<g+p.m then 1 else 0))-b)) at h
    simp only [layerAfter,stop,if_true,selectedCenter,choose_shift,park_state,side_state,s,eb,el,park_lock]
    have xy:(0<p.m)↔(0<(p.m:Int)):=by omega
    simp only [AFBridge.out,greedy,balance,stop,if_true,Int.natCast_one,xy]
    simp only [true_and,Int.add_zero,show (1:Int)+1=2 by decide,show ∀ x:Int,x-1-1=x-2 by intro;omega]
    change { a := _, l := _, b := _ } = (⟨a - min a (2-(if 0<(p.m:Int)∧ b<g+p.m then 1 else 0))+l+max 0 (g+p.m-2+min a (2-(if 0<(p.m:Int)∧ b<g+p.m then 1 else 0))-b), p.y, max 0 (-(g+p.m-2+min a (2-(if 0<(p.m:Int)∧ b<g+p.m then 1 else 0))-b))⟩ : State)
    congr 1 <;> omega
  · have hzero:p.stop=0:=by have hh:=leg.bit;omega
    have hy:p.y≤1:=by have hh:=leg.release;omega
    have cent:chosenCenter p=p.y:=by unfold chosenCenter;omega
    have h:=ordinary_state_algebra a b g p.m ha hb hg hi
    change a-z+max 0 ((p.m:Int)-(B-z))=
        a-min a 1+max 0 (g+p.m-1+min a 1-b) ∧
      max 0 (B-z-p.m)=max 0 (-(g+p.m-1+min a 1-b)) at h
    simp only [layerAfter,stop,if_false,selectedCenter,choose_shift,side_lock,side_state,s,eb,el,cent]
    simp only [AFBridge.out,greedy,balance,hzero,Int.natCast_zero,Int.add_zero,Int.sub_zero,Nat.zero_ne_one,false_and,if_false]
    change { a := _, l := _, b := _ } = (⟨a-min a 1+max 0 (g+p.m-1+min a 1-b), (p.y:Int)+l, max 0 (-(g+p.m-1+min a 1-b))⟩ : State)
    congr 1 <;> omega

theorem parking_rebate_exact (v:Row) (r:Layer) (p:Pick)
    (leg:LegalAF r (asState v) p (greedy r (asState v) p)) (stop:p.stop=1):
    (0<p.m ∧ ((centerStep v r).x+(centerStep v r).b=(centerStep v r).l∨
      (p.m:Int)>(centerStep v r).b))↔(0<p.m∧greedy r (asState v) p<2):=by
  let g:Int:=r.realHole.toNat
  let a:=(asState v).a
  let b:=v.b
  let B:=b+1-g
  let z:Int:=if 0<a∧0<B then 1 else 0
  have hg:0≤g∧g≤1:=by cases hr:r.realHole <;> simp [g,hr]
  have s:asState (centerStep v r)=⟨a-z,v.l,B-z⟩:=step_state v r
  have ea:(centerStep v r).x+(centerStep v r).b=(centerStep v r).l ↔ a-z=0:=by
    have x:=congrArg State.a s
    change (centerStep v r).x+(centerStep v r).b-(centerStep v r).l=a-z at x
    omega
  have eb:(centerStep v r).b=B-z:=congrArg State.b s
  rw [ea,eb]
  have h:=rebate_equiv a b g p.m leg.valid.1 leg.valid.2.2 hg (by omega)
  change (0<(p.m:Int) ∧ (a-z=0∨(p.m:Int)>B-z))↔ 
      0<(p.m:Int)∧min a (2-(if 0<(p.m:Int)∧b<g+p.m then 1 else 0))<2 at h
  unfold greedy
  simp only [stop,Int.natCast_one,true_and,show (1:Int)+1=2 by decide]
  have eqb:(asState v).b=b:=rfl
  rw [eqb]
  have m:(0<p.m)↔0<(p.m:Int):=by omega
  simpa only [m] using h

theorem center_cost (v:Row) (r:Layer):(centerStep v r).c=v.c+1+v.x+2*v.b:=rfl

theorem layer_fee_exact (v:Row) (r:Layer) (p:Pick)
    (leg:LegalAF r (asState v) p (greedy r (asState v) p)):
    (layerAfter v r p).c=v.c+1+AFBridge.cut (asState v)+(fee r p (greedy r (asState v) p):Int):=by
  have cutv:AFBridge.cut (asState v)=v.x+2*v.b:=by simp [AFBridge.cut,asState];omega
  rw [cutv]
  by_cases stop:p.stop=1
  · have e:=parking_rebate_exact v r p leg stop
    have cost:(layerAfter v r p).c=
      v.c+1+v.x+2*v.b+sideFee r p+3-
        2*(if 0<p.m∧greedy r (asState v) p<2 then (1:Int) else 0)+chosenSide p:=by
      simp only [layerAfter,stop,if_true,selectedCenter,shift,park,pickSide,center_cost,e,Int.add_zero]
    rw [cost]
    have h:2≤(r.side.take p.m).sum+3+(if p.y=2 then 1 else 0):=by omega
    unfold fee
    simp only [stop,Int.natCast_one,Nat.mul_one,true_and,show (1:Int)+1=2 by decide,sideFee,chosenSide]
    rw [Int.ofNat_sub (by split <;> omega)]
    push_cast
    repeat' first | omega | split
  · have hzero:p.stop=0:=by have hh:=leg.bit;omega
    have hy:p.y≤1:=by have hh:=leg.release;omega
    have ny:p.y≠2:=by omega
    simp [layerAfter,stop,selectedCenter,shift,pickSide,center_cost,sideFee,fee,hzero,ny]
    omega

#print axioms layer_state_exact
#print axioms parking_rebate_exact
#print axioms layer_fee_exact
end TeachingExactRow
