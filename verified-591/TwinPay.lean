import TwinGeometry
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

variable {G : Adj T} {h m g : Nat}

theorem Twins.depths (w : Twins G A u y v) {H J : Holes} (dy : Axis T y u 1)
    (dv : Axis T v u 1) (cy : ChosenGroups T A H u y m g)
    (cv : ChosenGroups T A J u v m g) (s h : Nat) :
    forkDepths T A y s h m g=forkDepths T A v s h m g := by
  have e := G.vector_adjust A w.valid w.ne w.left m g
  rw [w.eq,G.vector_adjust A w.valid w.ne w.right m g] at e
  obtain ⟨a,b⟩ := Prod.mk.inj (Prod.mk.inj e).2
  obtain ⟨gy,sy,yy⟩ := fork_depths cy dy s h
  obtain ⟨gv,sv,yv⟩ := fork_depths cv dv s h
  have ext (k l : Bins) (a : k.G=l.G) (b : k.S=l.S) (c : k.Y=l.Y) : k=l := by
    cases k; cases l; simp_all only [Bins.mk.injEq,and_self]
  apply ext
  · rw [gy,gv,a]
  · rw [sy,sv,outer_points dy dv]
  · rw [yy,yv,b]
#print axioms Twins.depths

theorem Twins.pay (w : Twins G A u y v) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) {need : Bool} {base : Nat}
    (fy : ArithmeticFork T s A need y h m g base)
    (fv : ArithmeticFork T s A need v h m g base) :
    pricesOf (payCalls T s A ⟨need,y,h,m,g,base⟩)=
    pricesOf (payCalls T s A ⟨need,v,h,m,g,base⟩) := by
  obtain ⟨_,_,_,ey,py,_,cy⟩ := fy.entry vs ns
  obtain ⟨_,_,_,ev,pv,_,cv⟩ := fv.entry vs ns
  have ay := (ey.axis vs ns va ha).1
  have av := (ev.axis vs ns va ha).1
  have dy := ay.first_axis py
  have dv := av.first_axis pv
  have a : ascent T y 1=u := ((G.kid w.valid w.ne).mp w.left).2.2
  have b : ascent T v 1=u := ((G.kid w.valid w.ne).mp w.right).2.2
  rw [a] at dy cy
  rw [b] at dv cv
  funext t c
  apply propext
  simp only [pay_calls,w.depths dy dv cy cv s h,w.allowed_eq dy dv ay av]
#print axioms Twins.pay
end Scan
end P2775Temporal
