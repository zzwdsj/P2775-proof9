import FinalIntCapacity
namespace P2775Temporal.Scan.Phys
abbrev Batch := Nat × Nat
abbrev Caps := Nat × Nat
def Within (n : Nat) (c : Caps) := c.1≤8*(n*n) ∧ c.2≤72*(n*n)
def ValidBatch (n : Nat) (b : Batch) := b.1≤4*(n*n) ∧ b.2≤36*(n*n)
def buffers (c : Caps) (b : Batch) :=
  ((Vec.mk 0 c.1 0).batch b.1,(Vec.mk 0 (max c.2 b.1) 0).batch b.2)
def retained (c : Caps) (b : Batch) :=
  ((buffers c b).1.cap,(buffers c b).2.cap)
-- Old cur is charged on its production, including destruction after a trim.
def work (c : Caps) (b : Batch) :=
  let v := buffers c b
  22*(2*b.1+v.1.moved)+5*(3*b.2+v.2.moved)+b.1+3*b.2+2

variable {n : Nat} {c : Caps} {b : Batch}
theorem reuse_step (p : 0<n) (h : Within n c) (g : ValidBatch n b) :
    Within n (retained c b) ∧ work c b≤lifeEvents n := by
  have a := grow ⟨0,c.1,0⟩ b.1 (Nat.zero_le _)
  have d := clear_reserve c.2 b.1 b.2 (36*(n*n)) (by have := h.2; omega)
    (by have := g.1; omega) g.2
  have := Nat.mul_pos p p
  simp only [Within,ValidBatch,retained,buffers,work,lifeEvents] at *
  omega
#print axioms reuse_step

-- Two arbitrary growth prefixes, plus reserve before any push. The old and
-- new allocations can coexist. The two vectors never reallocate together.
theorem transient (h : Within n c) (g : ValidBatch n b)
    (i j : Nat) (a : i≤b.1) (d : j≤b.2) :
    let r := ((Vec.mk 0 c.1 0).batch i).cap
    let u := ((Vec.mk 0 (max c.2 b.1) 0).batch j).cap
    22*(c.1+r)+5*c.2≤3*peakCells n ∧
    22*r+5*(c.2+u)≤3*peakCells n ∧
    22*(2*r)+5*u≤3*peakCells n ∧ 22*r+5*(2*u)≤3*peakCells n := by
  have x := grow ⟨0,c.1,0⟩ i (Nat.zero_le _)
  have y := grow ⟨0,max c.2 b.1,0⟩ j (Nat.zero_le _)
  simp only [Within,ValidBatch,peakCells,Nat.mul_add,Nat.mul_left_comm n 2,Nat.add_mul] at *
  omega
#print axioms transient

def travel (c : Caps) : List Batch → Caps × Nat
  | [] => (c,0)
  | b::bs =>
    let t := travel (retained c b) bs
    (t.1,work c b+t.2)

theorem reuse_all (p : 0<n) (h : Within n c) (bs : List Batch)
    (ok : ∀ x∈bs, ValidBatch n x) :
    Within n (travel c bs).1 ∧ (travel c bs).2≤bs.length*lifeEvents n ∧
    ∀ l r, bs=l++r → Within n (travel c l).1 := by
  induction bs generalizing c with
  | nil =>
    simp only [travel,List.length_nil,Nat.zero_mul,Nat.le_refl,true_and,and_true,h]
    intro l r e
    have := (List.append_eq_nil_iff.mp e.symm).1
    subst l; exact h
  | cons b bs ih =>
    obtain ⟨a,d⟩ := reuse_step p h (ok b (.head _))
    obtain ⟨f,k,u⟩ := ih a (fun x m => ok x (.tail _ m))
    simp only [travel,List.length_cons,Nat.succ_mul]
    refine ⟨f,by omega,?_⟩
    intro l r e
    cases l with
    | nil => exact h
    | cons x xs =>
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      exact u xs r eq
#print axioms reuse_all
end P2775Temporal.Scan.Phys
