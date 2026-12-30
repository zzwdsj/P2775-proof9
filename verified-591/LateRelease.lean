import EarlyUse
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + (n+1)

theorem tri_twice (n : Nat) : 2*tri n=n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tri,Nat.mul_add,ih,Nat.succ_mul n (n+1+1),Nat.mul_succ n (n+1)]; omega
#print axioms tri_twice

theorem tri_save (n : Nat) : tri n=n*(n-1)/2+n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [tri,Nat.add_sub_cancel,Nat.mul_comm (n+1) n,← tri_twice]
    omega
#print axioms tri_save

def lockMore (t : EntryState) (y : Nat) : EntryState := {t with l:=t.l+y}

theorem lock_add (t : EntryState) (y z : Nat) :
    lockMore (lockMore t y) z=lockMore t (y+z) ∧ cut (lockMore t y)=cut t+y := by
  simp [lockMore,cut,Nat.add_assoc]
  <;> omega
#print axioms lock_add

def Plain (r : Layer) := r.canStop=0 ∧ r.side=[] ∧ r.terminal=false

def walkPick (t : EntryState) (g y : Nat) : Pick := ⟨g,0,0,early t,y⟩
def walkNext (r : Layer) (t : EntryState) (g : Nat) := out r t (walkPick t g 0)

theorem walk_legal (plain : Plain r) (debit : d≤t.need.toNat)
    (real : r.realHole=false → d=0) (hy : y≤1) :
    Legal r t (walkPick t d y) ∧ localFee r (walkPick t d y)=d*(r.idx-1) := by
  have ds0 : ds r (walkPick t d y)=0 := by
    cases e : r.realHole
    · simp [ds,dc,walkPick,e,real e]
    · simp [ds,dc,e]
  refine ⟨⟨debit,by rw [ds0]; exact Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
    by simp [plain.2.2],Nat.min_le_left _ _,Nat.min_le_right _ _,hy⟩,?_⟩
  simp [localFee,ds0,walkPick,ds,dc,plain.2.1,show y≠2 by omega]
#print axioms walk_legal

theorem walk_lock (r : Layer) (t : EntryState) (d y z : Nat) :
    out r (lockMore t z) (walkPick (lockMore t z) d y)=lockMore (walkNext r t d) (z+y) := by
  simp [walkNext,walkPick,lockMore,out,early,own,dc]
  <;> omega
#print axioms walk_lock

inductive Walk : EntryState → List Layer → EntryState → Nat → Prop where
  | nil {t} : Walk t [] t 0
  | cons {r t d cs u n} : Plain r → d≤t.need.toNat → (r.realHole=false → d=0) →
      Walk (walkNext r t d) cs u n →
      Walk t (r::cs) u (d*(r.idx-1)+cut (walkNext r t d)+n)

theorem Walk.build (w : Walk t cs u n) (hy : y≤cs.length)
    (tail : Run (lockMore u (z+y)) rs m) :
    Run (lockMore t z) (cs++rs) (n+cs.length*z+tri y+m) := by
  induction w generalizing y z with
  | nil =>
    have e : y=0 := by simpa using hy
    simpa [e,tri] using tail
  | @cons r t d cs u n plain debit real w ih =>
    simp only [List.length_cons] at hy
    let v := y-cs.length
    have bit : v≤1 := by unfold v; omega
    have small : y-v≤cs.length := by unfold v; omega
    have eq : z+v+(y-v)=z+y := by unfold v; omega
    have next := ih (z:=z+v) small (by rw [eq]; exact tail)
    obtain ⟨legal,fee⟩ := walk_legal (t:=lockMore t z) plain debit real bit
    rw [← walk_lock] at next
    have run := Run.cons legal next
    rw [fee,walk_lock,(lock_add _ _ 0).2] at run
    have price : (z+v)+cs.length*(z+v)+tri (y-v)=(cs.length+1)*z+tri y := by
      rw [Nat.succ_mul,Nat.mul_add]
      by_cases l : y≤cs.length
      · rw [show v=0 by unfold v; omega,Nat.mul_zero,Nat.sub_zero]; omega
      · rw [show v=1 by unfold v; omega,show y=cs.length+1 by omega,Nat.mul_one,
            Nat.add_sub_cancel,tri]; omega
    simp only [List.cons_append,List.length_cons]
    exact (show _ from by
      rw [show d*(r.idx-1)+cut (walkNext r t d)+n+(cs.length+1)*z+tri y+m =
        d*(r.idx-1)+(cut (walkNext r t d)+(z+v))+(n+cs.length*(z+v)+tri (y-v)+m) by omega]
      exact run)
#print axioms Walk.build

end Scan
end P2775Temporal
