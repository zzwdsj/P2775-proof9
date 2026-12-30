import OtherCollect
namespace P2775Temporal
namespace Scan
open Pay

theorem descending (d i : Nat) :
    (List.range' i d).map (fun x => i+d-x)=(List.range' 1 d).reverse := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    rw [List.range'_succ,List.map_cons,List.range'_concat,List.reverse_append]
    rw [show i+(d+1)=i+1+d by omega,ih]
    simp; omega
#print axioms descending

def chooseRow (f : Bool) (p : Prop) [Decidable p] (l : List Nat) :=
  if p ↔ f=true then l else []

theorem chain_release (d : Nat) (ls : List Nat) (f : Bool) :
    (((List.range' 1 (d+1)).filter (relFlag (d+1) ls f)).map (fun i => d+1-i)).Perm
      (chooseRow f False [0] ++ chooseRow f (d+1∈ls) (List.range' 1 d)) := by
  have e : (List.range' 1 d).filter (relFlag (d+1) ls f) =
      chooseRow f (d+1∈ls) (List.range' 1 d) := by
    unfold chooseRow
    split
    · apply List.filter_eq_self.mpr
      intro x m
      have := List.mem_range'_1.mp m
      simp only [relFlag,decide_eq_true_eq,show x<d+1 by omega,true_and]; assumption
    · apply List.filter_eq_nil_iff.mpr
      intro x m
      have := List.mem_range'_1.mp m
      simp only [relFlag,decide_eq_true_eq,show x<d+1 by omega,true_and]; assumption
  rw [List.range'_concat,List.filter_append,e,List.map_append]
  apply List.Perm.trans List.perm_append_comm
  apply List.Perm.append
  · cases f <;> simp [relFlag,chooseRow,show 1+d=d+1 by omega]
  · unfold chooseRow
    split
    · rw [show d+1=1+d by omega,descending]
      exact List.reverse_perm _
    exact List.Perm.refl _
#print axioms chain_release
end Scan
end P2775Temporal
