import FrontStep
namespace P2775Temporal
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs : List Layer} {n : Nat}

def holes (r : Layer) := r.realHole.toNat + r.side.length
def targets (r : Layer) := 1+r.canStop
def right (t : EntryState) := t.a+t.l+t.b.toNat
def left (t : EntryState) := (-t.b).toNat

theorem Legal.right_bound (g : Legal r t p) :
    right t ≤ targets r + right (out r t p) := by
  have h := g.balance.1
  have b : (out r t p).b=t.b+(own r t p : Int)+p.m-1-p.stop+p.x := rfl
  have := g.use
  have := g.parking
  unfold right targets
  omega
#print axioms Legal.right_bound

theorem Legal.left_bound (g : Legal r t p) :
    t.need.toNat ≤ holes r + (out r t p).need.toNat ∧
    left t + t.need.toNat ≤ holes r + left (out r t p) + (out r t p).need.toNat +
      (if r.idx=1 then 1 else 0) := by
  have h := g.balance.2
  have b : (out r t p).b=t.b+(own r t p : Int)+p.m-1-p.stop+p.x := rfl
  have use := g.use
  have cap := g.capacity
  have lim : p.give≤1 := Nat.le_trans g.debit (by cases t.need <;> decide)
  have room : p.give≤holes r ∧ own r t p+p.m+p.give≤holes r+(if r.idx=1 then 1 else 0) := by
    cases e : r.realHole <;> simp [holes,ds,dc,own,e] at cap ⊢
    all_goals repeat' first | omega | split
  unfold left
  constructor <;> omega
#print axioms Legal.left_bound

theorem Run.capacity (g : Run t rs n) :
    right t ≤ (rs.map targets).sum ∧ t.need.toNat ≤ (rs.map holes).sum ∧
    left t + t.need.toNat ≤ (rs.map holes).sum + (rs.map (fun z => if z.idx=1 then 1 else 0)).sum := by
  induction g with
  | nil h =>
    obtain ⟨a,l,b,d⟩ := h
    simp [right,left,a,l,b,d]
  | cons h _ ih =>
    have := h.left_bound
    have := h.right_bound
    simp only [List.map_cons,List.sum_cons]
    exact ⟨by omega,by omega,by omega⟩
#print axioms Run.capacity
end Scan
end P2775Temporal
