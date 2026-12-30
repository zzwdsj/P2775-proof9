import FinalRushLifeFields
namespace P2775Temporal.Scan.FinalIntegration.FinalRushLife
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushOwners
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def walkTape : List Tick → Vec → List Micro
  | [],_ => []
  | e::l,v =>
    (match e with
     | .enter _ => micro v (.push v.size)
     | .pop => micro v (.resize (v.size-1))
     | _ => []) ++ walkTape l (lineStep v e)

theorem walk_run (xs : List Tick) (v : Vec) (fit : v.size≤v.cap) :
    let w := xs.foldl lineStep v
    Life (w.cap+w.cap) (arena v) (walkTape xs v) (arena w) := by
  induction xs generalizing v with
  | nil => exact .nil (by simp [Fits,arena,fit])
  | cons e xs ih =>
    have ok : (lineStep v e).size≤(lineStep v e).cap := (line_fold [e] v fit).1
    have a := (line_fold [e] v fit).2.2.2.2
    change v.cap≤(lineStep v e).cap at a
    have b := (line_fold xs _ ok).2.2.2.2
    have t := ih _ ok
    dsimp only [List.foldl_cons]
    cases e with
    | enter i =>
      rw [walkTape]
      apply Life.join _ t
      apply (owner_steps v (.push v.size) fit rfl).weaken
      simp only [lineStep,extra,applyVec] at *
      split <;> omega
    | pop =>
      rw [walkTape]
      apply Life.join _ t
      apply (owner_steps v (.resize (v.size-1)) fit (Nat.sub_le _ _)).weaken
      simp only [lineStep,extra,applyVec] at *
      split <;> omega
    | edge | leave => exact t
#print axioms walk_run

noncomputable section
def LineLife (I : InputTree) (W : World) :=
  let xs := ticks (search I W)
  let w := lineVec xs
  let l := walkTape xs ⟨0,0,0⟩ ++ releaseTape w
  Life (4*I.n) zeroA l zeroA ∧
  ∀ x y, l=x++y → ∃ m, play zeroA x=some m ∧ Fits m (4*I.n) ∧ play m y=some zeroA ∧
    inputSlots I.adjacency+2*I.n+(m.cap+m.next)+10*(I.n+1)+64≤maxCells I.n

theorem path_life (b : Board I W) {es v out} (h : Full b es v out) : LineLife I W := by
  unfold LineLife
  intro xs w l
  have le : I.tree.vertices.length=I.n := List.length_range
  have pos : 0<I.n := by rw [← le]; exact List.length_pos_of_mem I.tree.root_mem
  have e : initialTicks I.adjacency W.holes W.robot I.n=xs++[] := by
    rw [List.append_nil]; exact (search_ticks ..).symm
  have c := (initial_prefix I.adjacency W.holes W.robot I.n
    (I.valid_iff.mpr b.start) xs [] e).2.2.1
  rw [le] at c
  have sizeBound : w.cap≤2*I.n := c
  have r : Life (4*I.n) zeroA l zeroA :=
    ((walk_run xs ⟨0,0,0⟩ (Nat.le_refl _)).weaken
      (show w.cap+w.cap≤4*I.n by omega)).join (h.2.2.1.weaken (by change w.cap≤_; omega))
  refine ⟨r,?_⟩
  intro x y cut
  obtain ⟨m,p,g,q⟩ := r.cut x y cut
  have input : inputSlots I.adjacency≤I.n*I.n := by
    rw [← le]
    exact map_cap _ _ _ fun u mem => distinct_length (I.adjacency.nd u mem)
      fun z a => ((I.adjacency.edges u mem z).mp a).2.1
  have sq := Nat.mul_le_mul_left I.n pos
  have := g.2.2
  refine ⟨m,p,g,q,?_⟩
  unfold maxCells
  omega
#print axioms path_life
end

end P2775Temporal.Scan.FinalIntegration.FinalRushLife
