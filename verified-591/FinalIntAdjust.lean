import FinalIntPayment
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World} {x : Ticket}

def digits (a b : List Nat) (m : Nat) :=
  let out := (a.length:Int)-m
  if 0≤out then a.take out.toNat else b.take (-out).toNat

theorem adjust_loop (a b : List Nat) (m : Nat) (size : a.length+b.length≤999)
    (ok : m≤a.length+b.length) :
    let out := (a.length:Int)-m
    let v := digits a b m
    fits32 out ∧ fits32 (-out) ∧ (0≤out → out.toNat≤a.length) ∧
    (out<0 → (-out).toNat≤b.length) ∧ v.length=out.natAbs ∧
    v.sum=(cppAdjust a b m).1 ∧ (cppAdjust a b m).2.length=m ∧
    ∀ i, i≤v.length → fits32 (i:Int) ∧ (v.take i).sum≤(cppAdjust a b m).1 := by
  intro out v
  have e : v.sum=(cppAdjust a b m).1 := by
    unfold v digits cppAdjust; dsimp only; split <;> rfl
  have l : v.length=out.natAbs := by
    unfold v digits out; dsimp only; split <;> rw [List.length_take] <;> omega
  have r : (cppAdjust a b m).2.length=m := by
    unfold cppAdjust; dsimp only; split
    · simp only [List.length_drop]; omega
    · simp only [ordered,(nearest_perm _ _).length_eq,List.length_append,List.length_take]; omega
  unfold out at *
  unfold fits32
  refine ⟨by omega,by omega,by omega,by omega,l,e,r,?_⟩
  intro i hi
  have g := shorter_take id v hi
  simp [P2775Temporal.weight] at g
  exact ⟨by omega,by rw [← e]; exact g⟩
#print axioms adjust_loop

def AdjustedOK (b : Vectors) (x : Ticket) :=
  let i := x.2.m-1
  let g := x.2.g
  let a := digits b.yf b.yo i
  let c := digits b.gf b.go g
  i≤b.yf.length+b.yo.length ∧ g≤b.gf.length+b.go.length ∧
  x.2.base=x.1+(b.adjust x.2.m g).1 ∧
  ∀ u v, u≤a.length → v≤c.length →
    fits32 ((x.1:Int)+(a.take u).sum) ∧
    fits32 ((x.1:Int)+(a.take u).sum+(c.take v).sum) ∧
    x.1+(a.take u).sum+(c.take v).sum≤x.2.base

theorem scan_adjust (b : Vectors) (blocked : Nat) (fixed need : Bool) (y h walk : Nat)
    (m : x∈b.mScan blocked fixed need y h walk) (sy : b.sizeY≤999) (sg : b.sizeG≤999)
    (lim : x.2.base≤3003000) : AdjustedOK b x := by
  obtain ⟨i,mi,a⟩ := List.mem_flatMap.mp m
  have rng := List.mem_range'_1.mp mi
  dsimp only at a
  split at a
  · rename_i ok
    obtain rfl := List.mem_singleton.mp a
    simp only [Vectors.sizeY,Vectors.sizeG] at sy sg rng ok
    simp only [AdjustedOK,Vectors.adjust] at lim ⊢
    refine ⟨by omega,by omega,trivial,?_⟩
    intro u v hu hv
    have yi := (adjust_loop b.yf b.yo (i-1) (by omega) (by omega)).2.2.2.2.2.2.2 u hu
    have gi := (adjust_loop b.gf b.go (((b.y0:Int)+b.gf.length-blocked-i).toNat) sg (by omega)).2.2.2.2.2.2.2 v hv
    unfold fits32
    omega
  contradiction
#print axioms scan_adjust

theorem ticket_adjust (j : Job T W) (m : x∈tickets j) :
    ∃ z∈j.adj.seeds W.robot, AdjustedOK (seedVectors j z) x := by
  obtain ⟨z,mz,a⟩ := List.mem_flatMap.mp m
  rw [j.adj.counted_eq j.vs j.ns W.holes mz] at a
  have seed := (List.mem_filter.mp ((first_only (j.adj.seenKey W.holes) []
    ((j.adj.seeds W.robot).filter (probeGuard T W.robot W.holes))).1 mz)).1
  obtain ⟨sy,sg,_⟩ := vector_cap j seed
  have hi := Nat.le_of_lt_succ j.hi
  have lim := (ticket_base j m).2.2.2
  refine ⟨z,seed,?_⟩
  cases z <;> exact scan_adjust _ _ _ _ _ _ _ a (Nat.le_trans sy hi) (Nat.le_trans sg hi) lim
#print axioms ticket_adjust
end P2775Temporal.Scan.Phys
