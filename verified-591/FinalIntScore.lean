import FinalIntBudget
import MainCppAccess
namespace P2775Temporal.Scan.Phys
variable {n K H i B : Nat} {rs cs : List Layer} {L : Calls} {r : Layer}
def ScoreOK (rs : List Layer) (x : EntryState × Nat) :=
  let v := (x.2:Int)+lower rs x.1
  let w := v-(x.1.a+x.1.l:Nat)
  fits32 x.1.b ∧ fits32 (-x.1.b) ∧ fits32 (x.1.b.natAbs:Int) ∧
  fits32 v ∧ fits32 w ∧ fits32 (w-x.1.b.natAbs) ∧
  w-x.1.b.natAbs=↑(cppScore rs x) ∧ v<1000000000

theorem score_safe (a : CppAt n K H i rs L) (ne : rs≠[]) (x : EntryState × Nat) (m : x∈L) :
    ScoreOK rs x := by
  have key := a.frame.keys x m
  simp only [KeyRange,keyOf] at key
  have := a.hi
  have := a.tk
  have := a.hh
  have := (table_price a.hi a.frame.safe x m).1
  have := Nat.le_trans (lower_bound_size rs x.1)
    (Nat.mul_le_mul (Nat.le_trans a.size (Nat.le_of_lt a.hi)) (show cut x.1≤2000 by unfold cut; omega))
  have := cpp_score_signed ne x
  unfold ScoreOK fits32
  dsimp only
  omega
#print axioms score_safe

theorem after_chain (a : CppAt n K H i (cs++rs) L) (ne : cs≠[])
    (pl : ∀ r∈cs, Plain r) (edge : Boundary rs) (bud : B≤infCost)
    (x : EntryState × Nat)
    (m : x∈switchRow (cppSaved B rs (cppCorridor i n B cs rs L))) :
    CppColumns n x.1 ∧ ScoreOK rs x := by
  refine ⟨(a.best_columns ne pl edge bud x m).1,?_⟩
  rw [(a.chain ne pl bud).1] at m
  exact score_safe (a.chain ne pl bud).2.1 (cpp_span pl edge).2 x m
#print axioms after_chain

theorem terminal_safe (a : CppAt n K H i [r] L) (t : EntryState) (v : Nat) (m : (t,v)∈L) :
    let z := lastPick t 0
    let u := lastM r t
    let k := u.toNat+ds r z
    let p := (cppPrefix r.side)[k]?.getD 0
    fits32 (1-(t.a:Int)) ∧ fits32 (1-(t.a:Int)-t.b) ∧ fits32 u ∧ fits32 (u+ds r z) ∧
    (0≤u → u+ds r z≤(r.side.length:Int) →
      k≤r.side.length ∧ (cppPrefix r.side)[k]?=some p ∧
      fits32 ((v:Int)+p) ∧ fits32 ((t.need.toNat:Int)*(r.idx-1:Nat)) ∧
      (v:Int)+p+(t.need.toNat:Int)*(r.idx-1:Nat)<1000000000) := by
  intro z u k p
  have key := a.frame.keys (t,v) m
  simp only [KeyRange,keyOf] at key
  have hi := a.hi
  have := a.tk
  have := a.hh
  have bit : t.need.toNat≤1 := by cases t.need <;> decide
  have d : ds r z≤1 := Nat.le_trans (Nat.sub_le _ _) bit
  have o : own r t z≤1 := by unfold own; split <;> omega
  have eu : u=1-(t.a:Int)-t.b-own r t z := rfl
  unfold fits32
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro pos cap
  have fit : k≤r.side.length := by unfold k; omega
  have massCap := (a.frame.safe t v m).1
  simp [mass,units] at massCap
  have env := a.frame.env r (.head _)
  have row : Small r.side 3999 := ⟨by omega,fun x hx => Nat.le_trans (env.2 x hx) (by omega)⟩
  obtain ⟨w,eq,top⟩ := all_prefix row k fit
  have ep : p=w := by simp [p,eq]
  have price : v≤50000000 := (table_price a.hi a.frame.safe (t,v) m).1
  have fee := Nat.mul_le_mul bit (show r.idx-1≤999 by omega)
  rw [← Int.natCast_mul]
  exact ⟨fit,by rw [ep]; exact eq,by omega,by omega,by omega⟩
#print axioms terminal_safe
end P2775Temporal.Scan.Phys
