import ArrayIndex
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

def units (r : Layer) := 1+r.side.length
def mass (rs : List Layer) := (rs.map units).sum

theorem lb_bound (room : Layer → Nat) (rs : List Layer) (q : Nat) :
    lb room rs q≤rs.length*q := by
  induction rs generalizing q with
  | nil => simp [lb]
  | cons r rs ih =>
    rw [lb,List.length_cons,Nat.succ_mul]
    have := Nat.le_trans (ih (q-room r)) (Nat.mul_le_mul_left rs.length (Nat.sub_le q _))
    omega
#print axioms lb_bound

theorem lower_bound_size (rs : List Layer) (t : EntryState) :
    lower rs t≤rs.length*cut t := by
  have e : cut t=right t+left t := by unfold cut right left; omega
  rw [e,Nat.mul_add]
  exact Nat.add_le_add (lb_bound _ _ _) (lb_bound _ _ _)
#print axioms lower_bound_size

theorem length_mass (rs : List Layer) : rs.length≤mass rs := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    simp only [mass,units,List.length_cons,List.map_cons,List.sum_cons] at *
    omega
#print axioms length_mass

theorem side_sum (l : List Nat) (ok : ∀ x∈l, x≤n) :
    (l.take k).sum≤l.length*n := by
  induction l generalizing k with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,Nat.succ_mul]
    cases k with
    | zero => simp
    | succ k =>
      rw [List.take_succ_cons,List.sum_cons]
      have := ih (k:=k) (fun y m => ok y (.tail _ m))
      have := ok x (.head _)
      omega
#print axioms side_sum

theorem fee_size (g : Legal r t p) (idx : r.idx≤n) (dep : ∀ x∈r.side, x≤n) :
    localFee r p≤units r*n+4 := by
  have lim := side_sum (k:=p.m+ds r p) r.side dep
  have one : p.give≤1 := Nat.le_trans g.debit (by cases t.need <;> decide)
  have small := Nat.mul_le_mul one (show r.idx-1≤n by omega)
  have := g.bit
  rw [localFee,units,Nat.add_mul]
  split <;> omega
#print axioms fee_size

theorem cut_step (g : Legal r t p) : cut (out r t p)≤cut t+units r+4 := by
  have av := g.balance.1
  have bit := g.bit
  have use := g.use
  have rel := g.release
  have cap := g.capacity
  have own1 : own r t p≤1 := by unfold own; split <;> omega
  have b : (out r t p).b=t.b+own r t p+p.m-1-p.stop+p.x := rfl
  unfold cut units
  omega
#print axioms cut_step

-- Every ordinary prefix, even before pruning. A sweep with any extra releases
-- is priced by the ordinary prefix with the same last-Y allocation.
inductive Segment : EntryState → List Layer → EntryState → Nat → Prop where
  | nil {t} : Segment t [] t 0
  | cons {r rs t u p d} : Legal r t p → Segment (out r t p) rs u d →
      Segment t (r::rs) u (localFee r p+cut (out r t p)+d)

theorem Segment.price (q : Segment t rs u d) (bounds : ∀ r∈rs, r.idx≤n ∧ ∀ x∈r.side, x≤n)
    (small : cut t+5*mass rs≤7*n) :
    cut u≤7*n ∧ d≤12*mass rs*n := by
  induction q with
  | nil => exact ⟨by omega,Nat.zero_le _⟩
  | @cons r rs t u p d g _ ih =>
    have e : mass (r::rs)=units r+mass rs := by simp [mass]
    rw [e] at small ⊢
    have hu : 1≤units r := by unfold units; omega
    have cut' := cut_step g
    have sm : cut (out r t p)+5*mass rs≤7*n := by omega
    obtain ⟨last,price⟩ := ih (fun r h => bounds _ (.tail _ h)) sm
    have fee := fee_size g (bounds _ (.head _)).1 (bounds _ (.head _)).2
    have le := Nat.mul_le_mul_right n hu
    rw [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc 12 (mass rs)]
    rw [Nat.mul_assoc] at price
    omega
#print axioms Segment.price

theorem int_margin (n : Nat) (hi : n<1000) :
    100*n*n+4*n+4<infCost ∧ infCost+100*n*n+4*n+4≤2147483647 := by
  have := Nat.mul_le_mul (show 100*n≤100*999 by omega) (show n≤999 by omega)
  unfold infCost
  omega
#print axioms int_margin

end Scan
end P2775Temporal
