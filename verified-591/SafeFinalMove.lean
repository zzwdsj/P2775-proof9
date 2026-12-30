import SafeFinalArithmetic
import DepthAdjust
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local

def MoveOK (f o : List Nat) (m cost : Nat) :=
  let out := (f.length:Int)-m
  let v := if 0 ≤ out then f else o
  let a := cppAdjust f o m
  Machine out ∧ Machine (-out) ∧ SliceOK v out.natAbs 999 ∧
  a.1=(v.take out.natAbs).sum ∧ a.1 ≤ 998001 ∧ a.2.length=m ∧
  (∀ x ∈ a.2, x+1 ≤ 1000) ∧
  (∀ i ≤ out.natAbs, cost+(v.take i).sum ≤ 4001001 ∧ Machine ((i:Int)+1) ∧
    (i < out.natAbs → Index i v.length)) ∧
  (0 ≤ out → out.toNat ≤ f.length) ∧
  (out < 0 → ∀ i ≤ out.natAbs, f.length+i ≤ m)

theorem move_ok {f o : List Nat} {m cost : Nat} (hf : DepthVec f 999) (ho : DepthVec o 999)
    (hm : m ≤ f.length+o.length) (cap : f.length+o.length ≤ 999)
    (hc : cost ≤ 3003000) : MoveOK f o m cost := by
  obtain ⟨a,b,c,d,e,h⟩ := adjust_guard hf ho hm cap hc
  have sum := c.2.1
  have lim : ((f.length:Int)-m).natAbs ≤ 999 := by omega
  unfold MoveOK
  refine ⟨a,b,c,?_,?_,?_,?_,h,fun p => (d p).1,fun p i hi => by have := e p; omega⟩
  · simp only [cppAdjust]
    split
    · rename_i p; rw [show ((f.length:Int)-m).toNat=((f.length:Int)-m).natAbs by omega]
    · rename_i p; rw [show (-((f.length:Int)-m)).toNat=((f.length:Int)-m).natAbs by omega]
  · simp only [cppAdjust]
    split
    · rename_i pos
      rw [if_pos pos] at sum
      rw [show ((f.length:Int)-m).toNat=((f.length:Int)-m).natAbs by omega]; omega
    · rename_i neg
      rw [if_neg neg] at sum
      rw [show (-((f.length:Int)-m)).toNat=((f.length:Int)-m).natAbs by omega]; omega
  · simp only [cppAdjust]
    split
    · simp only [List.length_drop]; omega
    · simp only [ordered,(nearest_perm _ _).length_eq,List.length_append,List.length_take]; omega
  · intro x hx
    simp only [cppAdjust] at hx
    split at hx
    · exact Nat.succ_le_succ (hf.2 x (List.mem_of_mem_drop hx))
    · have u := (nearest_perm id _).mem_iff.mp hx
      rcases List.mem_append.mp u with u|u
      · exact Nat.succ_le_succ (hf.2 x u)
      · exact Nat.succ_le_succ (ho.2 x (List.mem_of_mem_take u))
#print axioms move_ok
end P2775Temporal.Scan.Phys


