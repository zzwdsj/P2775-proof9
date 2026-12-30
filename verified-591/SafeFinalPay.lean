import SafeFinalDebit
import EntryBreaks
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local

open Pay
theorem offsets {d : Nat} (hd : d ≤ 999) (r z : Pay) :
    let U : List Int := [-1,d+1,d+1,3,0]
    let S' : List Int := [d+1,-1,1,d+1,0]
    U[code r]?=some (payU d r) ∧ S'[code z]?=some (payS d z) ∧
    -1 ≤ payU d r ∧ payU d r ≤ 1000 ∧ -1 ≤ payS d z ∧ payS d z ≤ 1000 ∧
    Machine (payU d r+payS d z) := by
  intro U S'
  have a : -1 ≤ payU d r ∧ payU d r ≤ 1000 := by cases r <;> simp [payU] <;> omega
  have b : -1 ≤ payS d z ∧ payS d z ≤ 1000 := by cases z <;> simp [payS] <;> omega
  exact ⟨by cases r <;> rfl,by cases z <;> rfl,a.1,a.2,b.1,b.2,by unfold Machine; omega⟩
#print axioms offsets

def PaySafe (v : Bins) (d base : Nat) (r z : Pay) :=
  let k := payCounts r z
  let start := base+2*((if r=NONE then 0 else 1)+(if z=NONE then 0 else 1))
  let g := start+(v.G.take k.cg).sum
  let s := g+(v.S.take k.cs).sum
  let total := s+(v.Y.take k.cy).sum
  let price := cppParking v d base r z
  Debit v.G k.cg start d ∧ Debit v.S k.cs g 0 ∧ Debit v.Y k.cy s d ∧
  start ≤ 3003004 ∧ g ≤ 3005002 ∧ s ≤ 3007000 ∧ total ≤ 3008998 ∧
  price=(total:Int)+(payU d r+payS d z) ∧ 0 ≤ price ∧ price ≤ 3010998 ∧
  Machine (price+payFront r z)

theorem pay_safe {v : Bins} {d base : Nat} {r z : Pay}
    (hg : DepthVec v.G 999) (hs : DepthVec v.S 999) (hy : DepthVec v.Y 999)
    (fit : v.fits (payCounts r z)) (hd : d ≤ 999) (hb : base ≤ 3003000)
    (ok : P2775Temporal.discount r z ≤ v.prefixSum (payCounts r z)+extras (d+1) r z) :
    PaySafe v d base r z := by
  obtain ⟨a,b,c,e,f,g,h,i⟩ := debits hg hs hy fit hd hb
  obtain ⟨_,_,p,q,u,w,_⟩ := offsets hd r z
  have cp := (counters r z).2.2.2.2.2.1
  have pos : 0 ≤ cppParking v d base r z := by rw [park_amount _ _ _ _ _ ok]; omega
  refine ⟨a,b,c,e,f,g,by rw [h]; exact i,?_,pos,?_,?_⟩
  all_goals
    simp only [cppParking,Machine,Int.natCast_add,Int.natCast_mul,
      apply_ite Int.ofNat] at *
    split <;> split <;> simp_all only [if_true,if_false] <;> omega
#print axioms pay_safe
end P2775Temporal.Scan.Phys

