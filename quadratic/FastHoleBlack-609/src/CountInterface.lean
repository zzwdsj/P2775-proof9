import CenteredCut
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

def CountOffer (T : RootedTree) (s : Nat) (A : Holes) (t : EntryState) (price : Nat) :=
  ∃ d y h H p P, ∃ c r : Nat, CountEntry T s A t.need d y h H p ∧
    Good T y P ∧ (∀ e∈P, e.1≤h) ∧ c≤2 ∧ t.b= - (c : Int) ∧
    CenterCost T y s h P H t.a t.l c r ∧
    price=p+d.length+h+2*P.length+r+(t.a+t.l+c)

def CountBudget (T : RootedTree) (w : World) (limit : Nat) :=
  ∃ t p f, CountOffer T w.robot w.holes t p ∧ SharedFront T w.robot w.holes t f ∧
    p+f+T.dep w.robot≤limit

variable {W : World}
theorem NetBudget.counted (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true)
    (g : NetBudget T W n) : CountBudget T W n := by
  obtain ⟨d,y,B,i,S,j,e,pk,route,fee⟩ := g
  obtain ⟨need,h,H,p,D,k,V,J,L,counts,don,pv,lv,rt,eq,same,le⟩ := e.to_counts vs ns va ha pk route
  obtain ⟨ax,vh,span⟩ := counts.axis vs ns va ha
  have size : V.length=S.length := by simpa [layers] using congrArg List.length lv
  obtain ⟨P,Q,rfl,rear,low,front⟩ := ax.split pv
  have div : Divide T y W.robot h P Q := ⟨ax,rear,low,front⟩
  obtain ⟨a,l,c,r,f,cap,rg,fg,bill⟩ := div.counted (span.imp_right (fun sp => sp.copy ns same)) eq vh same rt
  refine ⟨⟨a,l,-(c : Int),need⟩,p+d.length+h+2*P.length+r+(a+l+c),k+2*Q.length+f,
    ⟨d,y,h,H,p,P,c,r,counts,rear,low,cap,rfl,rg,rfl⟩,
    ⟨D,k,Q,f,don,front,by dsimp; omega,by simpa using fg,rfl⟩,?_⟩
  rw [joinStops,List.length_append,List.length_map] at size
  have := ax.dep
  omega

theorem CountBudget.net (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true)
    (g : CountBudget T W n) : NetBudget T W n := by
  obtain ⟨t,_,_,⟨d,y,h,H,p,P,c,r,counts,rear,low,_,neg,rg,rfl⟩,
    ⟨D,k,Q,f,don,front,_,fg,rfl⟩,bill⟩ := g
  obtain ⟨ax,_,_⟩ := counts.axis vs ns va ha
  have div : Divide T y W.robot h P Q := ⟨ax,rear,low,front⟩
  obtain ⟨J,e,eq,keep⟩ := counts.real vs ns va ha don
  rw [neg,Int.natAbs_neg] at fg
  have route := div.restore eq (rg.real.congr ax keep) fg
  refine ⟨d,y,J,_,_,_,e,ax.join rear low front,route,?_⟩
  rw [joinStops,List.length_append,List.length_map]
  have := ax.dep
  omega

theorem count_budget_iff (vs : T.valid W.robot)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true) (n : Nat) :
    SolvesWithin T W n ↔ W.robot=T.root ∨ (W.robot≠T.root ∧ CountBudget T W n) := by
  rw [net_budget_iff vs va ha]
  exact or_congr_right (and_congr_right fun ns =>
    ⟨NetBudget.counted vs ns va ha,CountBudget.net vs ns va ha⟩)

theorem prefix_count_iff (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true) (n : Nat) :
    PrefixBudget T W n ↔ CountBudget T W n := by
  have h := (prefix_budget_iff vs va ha n).symm.trans (count_budget_iff vs va ha n)
  simpa only [ne_eq,ns,not_false_eq_true,false_or,true_and] using h

#print axioms NetBudget.counted
#print axioms CountBudget.net
#print axioms count_budget_iff
#print axioms prefix_count_iff

end P2775Temporal
