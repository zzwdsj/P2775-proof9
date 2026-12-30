import SafeFinalGuards
import PriceArrays
namespace P2775Temporal.Scan.Phys

open Pay

def code : Pay → Nat
  | G => 0 | S => 1 | F => 2 | Y => 3 | NONE => 4

theorem counters (r z : Pay) :
    let k := payCounts r z
    code r < 5 ∧ code z < 5 ∧ k.cg ≤ 2 ∧ k.cs ≤ 2 ∧ k.cy ≤ 2 ∧ payFront r z ≤ 2 ∧
    k.cg+k.cs+k.cy+payFront r z ≤ 2 := by
  cases r <;> cases z <;> decide
#print axioms counters

def Debit (v : List Nat) (k cost d : Nat) :=
  SliceOK v k 999 ∧ (∀ i ≤ k, cost+(v.take i).sum ≤ cost+1998) ∧
  ∀ i < v.length, Index i v.length ∧ i+1 ≤ 999 ∧ ∃ x, v[i]?=some x ∧ x+d ≤ 1998

theorem debit_ok {v : List Nat} {k d : Nat} (h : DepthVec v 999)
    (fit : k ≤ v.length) (count : k ≤ 2) (hd : d ≤ 999) (cost : Nat) :
    Debit v k cost d := by
  refine ⟨slice_ok h fit,?_,?_⟩
  · intro i hi
    have := (slice_ok h (Nat.le_trans hi fit)).2.1
    omega
  · intro i hi
    have := h.1
    have := h.2 _ (List.getElem_mem hi)
    exact ⟨by unfold Index; omega,by omega,_,List.getElem?_eq_getElem hi,by omega⟩
#print axioms debit_ok

theorem debits {v : Bins} {d base : Nat} {r z : Pay}
    (hg : DepthVec v.G 999) (hs : DepthVec v.S 999) (hy : DepthVec v.Y 999)
    (fit : v.fits (payCounts r z)) (hd : d ≤ 999) (hb : base ≤ 3003000) :
    let k := payCounts r z
    let start := base+2*((if r=NONE then 0 else 1)+(if z=NONE then 0 else 1))
    let g := start+(v.G.take k.cg).sum
    let s := g+(v.S.take k.cs).sum
    Debit v.G k.cg start d ∧ Debit v.S k.cs g 0 ∧ Debit v.Y k.cy s d ∧
    start ≤ 3003004 ∧ g ≤ 3005002 ∧ s ≤ 3007000 ∧
    s+(v.Y.take k.cy).sum=start+v.prefixSum k ∧ start+v.prefixSum k ≤ 3008998 := by
  intro k start g s
  obtain ⟨_,_,cg,cs,cy,_,_⟩ := counters r z
  have a := debit_ok hg fit.1 cg hd start
  have b := debit_ok hs fit.2.1 cs (Nat.zero_le 999) g
  have c := debit_ok hy fit.2.2 cy hd s
  have p := a.2.1 k.cg (Nat.le_refl _)
  have q := b.2.1 k.cs (Nat.le_refl _)
  have t := c.2.1 k.cy (Nat.le_refl _)
  have u : start ≤ 3003004 := by unfold start; split <;> split <;> omega
  refine ⟨a,b,c,u,?_,?_,?_,?_⟩ <;> simp only [Bins.prefixSum,← Nat.add_assoc] at * <;> omega
#print axioms debits

end P2775Temporal.Scan.Phys
