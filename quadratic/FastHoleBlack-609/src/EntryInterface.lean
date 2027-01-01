import EntryTicket
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}
variable {R U K I F : List Wire} {D : Holes}

structure EntryState where
  a : Nat
  l : Nat
  b : Int
  need : Bool

-- All dependence on the rear is private to Offer. The first crossing is already paid.
def Offer (T : RootedTree) (s : Nat) (A : Holes) (t : EntryState) (price : Nat) :=
  ∃ d y H p h P, ∃ c r : Nat, Ticket T s A t.need d y H p ∧ Axis T y s h ∧
    Good T y P ∧ (∀ e∈P, e.1≤h) ∧ c≤2 ∧ t.b= - (c : Int) ∧
    RearCost T y s h P H t.a t.l c r ∧
    price=p+d.length+h+2*P.length+r+(t.a+t.l+c)

-- Future cost at the entrance of layer 1, excluding fixed backbone steps.
def SharedFront (T : RootedTree) (s : Nat) (A : Holes) (t : EntryState) (price : Nat) :=
  ∃ D k Q f, Donate T s A t.need D k ∧ Good T s Q ∧ t.b≤0 ∧
    FrontCost T s Q D t.a t.l t.b.natAbs f ∧ price=k+2*Q.length+f

def CutBudget (T : RootedTree) (w : World) (limit : Nat) :=
  ∃ t p f, Offer T w.robot w.holes t p ∧ SharedFront T w.robot w.holes t f ∧
    p+f+T.dep w.robot≤limit

variable {W : World}

theorem NetBudget.offer (vs : T.valid W.robot) (ns : W.robot≠T.root) (g : NetBudget T W n) :
    CutBudget T W n := by
  obtain ⟨d,y,H,i,S,j,e,pk,route,fee⟩ := g
  obtain ⟨need,D,k,p,t,don,eq,paid⟩ := e.ticket vs ns
  obtain ⟨h,ax,span⟩ := e.axis vs ns
  obtain ⟨P,Q,rfl,rear,low,front⟩ := ax.split pk
  have div : Divide T y W.robot h P Q := ⟨ax,rear,low,front⟩
  obtain ⟨a,l,c,r,f,cap,rg,fg,bill⟩ := div.extract span eq route
  refine ⟨⟨a,l,-(c : Int),need⟩,p+d.length+h+2*P.length+r+(a+l+c),k+2*Q.length+f,
    ⟨d,y,H,p,h,P,c,r,t,ax,rear,low,cap,rfl,rg,rfl⟩,
    ⟨D,k,Q,f,don,front,by dsimp; omega,by simpa using fg,rfl⟩,?_⟩
  rw [joinStops,List.length_append,List.length_map] at fee
  have := ax.dep
  omega

theorem CutBudget.net (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true)
    (g : CutBudget T W n) : NetBudget T W n := by
  obtain ⟨t,_,_,⟨d,y,H,p,h,P,c,r,tkt,ax,rear,low,_,neg,rg,rfl⟩,
    ⟨D,k,Q,f,don,front,_,fg,rfl⟩,bill⟩ := g
  have div : Divide T y W.robot h P Q := ⟨ax,rear,low,front⟩
  obtain ⟨J,i,e,eq,le,keep⟩ := tkt.redeem don va ha
  rw [neg,Int.natAbs_neg] at fg
  have route := div.restore eq (rg.congr ax keep) fg
  refine ⟨d,y,J,i,_,_,e,ax.join rear low front,route,?_⟩
  rw [joinStops,List.length_append,List.length_map]
  have := ax.dep
  omega

theorem cut_budget_iff (vs : T.valid W.robot)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true) (n : Nat) :
    SolvesWithin T W n ↔ W.robot=T.root ∨ (W.robot≠T.root ∧ CutBudget T W n) := by
  rw [net_budget_iff vs va ha]
  exact or_congr_right (and_congr_right fun ns =>
    ⟨NetBudget.offer vs ns,CutBudget.net va ha⟩)

-- CHECKPOINT cut_budget_iff 四类入口共享 (a,l,b,need) 的全局预算双向等价。Offer 仍用真实后方匹配，尚未替换为 C++ 排序枚举。
#print axioms NetBudget.offer
#print axioms CutBudget.net
#print axioms cut_budget_iff
end P2775Temporal
