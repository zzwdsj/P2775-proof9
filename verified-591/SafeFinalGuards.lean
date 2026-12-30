import SafeFinalSlice
namespace P2775Temporal.Scan.Phys

def Machine (x : Int) := -2147483648 ≤ x ∧ x ≤ 2147483647
def Index (x : Int) (size : Nat) := 0 ≤ x ∧ x < size ∧ size ≤ 2147483647

theorem adjust_guard {f o : List Nat} {m cost : Nat}
    (hf : DepthVec f 999) (ho : DepthVec o 999)
    (hm : m ≤ f.length+o.length) (cap : f.length+o.length ≤ 999)
    (hc : cost ≤ 3003000) :
    let out := (f.length:Int)-m
    let v := if 0 ≤ out then f else o
    Machine out ∧ Machine (-out) ∧ SliceOK v out.natAbs 999 ∧
    (0 ≤ out → out.toNat ≤ f.length ∧ f.length-out.toNat=m) ∧
    (out < 0 → f.length+(-out).toNat=m) ∧
    ∀ i ≤ out.natAbs, cost+(v.take i).sum ≤ 4001001 ∧
      Machine ((i:Int)+1) ∧ (i < out.natAbs → Index i v.length) := by
  intro out v
  have h : DepthVec v 999 ∧ out.natAbs ≤ v.length := by
    unfold v out
    split
    · exact ⟨hf,by omega⟩
    · exact ⟨ho,by omega⟩
  have len := h.1.1
  refine ⟨by unfold Machine out; omega,by unfold Machine out; omega,
    slice_ok h.1 h.2,by unfold out; omega,by unfold out; omega,?_⟩
  intro i hi
  have := (slice_ok h.1 (Nat.le_trans hi h.2)).2.1
  unfold Machine Index
  omega
#print axioms adjust_guard

end P2775Temporal.Scan.Phys
