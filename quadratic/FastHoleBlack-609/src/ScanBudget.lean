import ForwardBill
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}
variable {es : List Receipt} {e : Receipt} {P : List Pulse} {q : Pulse} {Y : List Nat}
variable {M R : PairList Nat} {u k X U V : List Nat} {F : List Wire} {b : List Supply} {c : Nat}

theorem plan_scan (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A)
    (neg : t.b≤0) (debit : RealDebit T s A t.need E d) (good : Good T s Q)
    (g : FrontPlan T s Q E F u k b) (sel : Selected T s Q E F b)
    (ha : u.length=t.a) (hl : k.length=t.l) (hc : b.length=t.b.natAbs) :
    ∃ n, Run t (rows T s A) n ∧ n≤d+2*Q.length+frontPrice T s F u k b := by
  obtain ⟨j,debt⟩ := debt_exists debit
  obtain ⟨M,R,Y,mat,source,price⟩ := plan_matrix g
  obtain ⟨L,et,ed,eq,ex,ey,low⟩ := matrix_layout vs ns va neg debt good g sel ha hl hc mat source
  obtain ⟨es,n,r,link,fit⟩ := L.replay
  have bill := L.bill r link fit
  have rebates := L.rebates (c:=b.length) r fit ex (by rw [ey]; exact mat.targets)
  refine ⟨n,by rw [← et]; exact r.run,?_⟩
  rw [← ed,← eq,price]
  omega
#print axioms plan_scan

variable {W : World}

theorem real_scan (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (g : RealBudget T W n) : ScanBudget T W n := by
  obtain ⟨t,p,E,d,Q,F,u,k,b,off,debit,good,neg,plan,sel,ha,hl,hc,bill⟩ := g
  obtain ⟨f,r,le⟩ := plan_scan vs ns va neg debit good plan sel ha hl hc
  exact ⟨t,p,f,off,r,by omega⟩
#print axioms real_scan

theorem real_iff_scan (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (n : Nat) :
    RealBudget T W n ↔ ScanBudget T W n :=
  ⟨real_scan vs ns va,ScanBudget.real vs ns va⟩
#print axioms real_iff_scan

theorem scan_budget_iff (vs : T.valid W.robot) (va : ValidHoles T.cutTree W.holes)
    (ha : W.holes W.robot=true) (n : Nat) :
    SolvesWithin T W n ↔ W.robot=T.root ∨ (W.robot≠T.root ∧ ScanBudget T W n) := by
  rw [real_budget_iff vs va ha]
  exact or_congr_right (and_congr_right fun ns => real_iff_scan vs ns va n)
#print axioms scan_budget_iff

theorem solves_iff_scan (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true) (n : Nat) :
    SolvesWithin T W n ↔ ScanBudget T W n := by
  rw [scan_budget_iff vs va ha]
  simp [ns]
#print axioms solves_iff_scan

end Scan
end P2775Temporal
