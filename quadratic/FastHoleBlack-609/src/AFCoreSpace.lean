import AFPreRunCharge
namespace P2775Temporal.AFBridge
open P2775Temporal P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged

-- Stack length charge for the actual visit(step*2,st) SMAWK recursion.
-- Each active stage holds at most nr reduced columns.
def reducedStackCells (fuel r:Nat) : Nat :=
  match fuel with
  | 0=>0
  | f+1=>r+reducedStackCells f (r/2)

theorem reduced_stack_linear (fuel r:Nat) :
    reducedStackCells fuel r≤2*r := by
  induction fuel generalizing r with
  | zero=>simp [reducedStackCells]
  | succ f ih=>
    have z:=ih (r/2)
    simp [reducedStackCells]
    omega

-- all(cols), ans(rows), st geometric live stack; two minima calls are
-- sequential, then lo/arg/bottom/prev/win/q/right and all groups are live.
-- Counts 32-bit words (lo uses two).
def selectorScratch (n m fuel:Nat) :=
  3*(n+m)+(n+m+reducedStackCells fuel n)+
  (n+m+reducedStackCells fuel m)+2*n+3*m
theorem selector_scratch_bound (n m fuel:Nat):
    selectorScratch n m fuel≤12*(n+m) := by
  have a:=reduced_stack_linear fuel n
  have b:=reduced_stack_linear fuel m
  unfold selectorScratch
  omega

-- Actual persistent and warm peak core sizes (simultaneous upper bounds,
-- not a heap allocator model). Count State as 4 words. Charge all A/Y
-- across the input as an upper bound even though only one box is live.
def coreSpace {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout):Nat :=
  let n:=T.vertices.length
  gridCells (wholeFastE G s A) (entryN T s A)+totalAYCells G s A+
  4*(exactSourceInit G s A L).length+
  4*(exactSourceFinal G s A L).length+
  4*(exactSourceFinalPair G s A L).2.length+
  (n+3)*(n+3)+9*(n+1)*(n+1)+4*9*(n+1)*(n+1)+
  (layoutSchedule n L).length*(scaleList n).length+
  3*((scaleList n).map fun K=>scheduledAt n K (layoutSchedule n L)).sum+
  20*n

theorem source_core_space {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A):
    coreSpace G s A L≤119000*(T.vertices.length+3)*(T.vertices.length+3) := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  have a:=source_entrance_grid_cells G s A
  have b:=total_AY_cells_bound G vs ns va ha
  have c:=source_initial_space G vs ns va ha nmax L eq
  have d:=source_final_label_space G vs ns va ha nmax L eq
  have e:=source_causal_total_writes G vs ns va ha nmax L eq
  have ⟨len,mass,th,ulen,win,pos,actual⟩:=layout_schedule_real_bounds vs va L eq
  have f:=Nat.mul_le_mul ulen (scale_length n)
  have g:=scheduled_total n xs mass th
  have q:n≤(n+3)*(n+3):=by have h:=Nat.mul_le_mul (show n≤n+3 by omega) (show 1≤n+3 by omega);simpa using h
  have r:n*n≤(n+3)*(n+3):=Nat.mul_le_mul (by omega) (by omega)
  have w:n*(n+1)≤(n+3)*(n+3):=Nat.mul_le_mul (by omega) (by omega)
  have z:(n+1)*(n+1)≤(n+3)*(n+3):=Nat.mul_le_mul (by omega) (by omega)
  change gridCells (wholeFastE G s A) (entryN T s A)≤6*(n+3)*(n+3) at a
  change totalAYCells G s A≤180*n*(n+1) at b
  change (exactSourceInit G s A L).length≤9*(n+1)*(n+1) at c
  change (exactSourceFinal G s A L).length≤14537*(n+1)*(n+1) at d
  change (exactSourceFinalPair G s A L).2.length≤14528*n*n at e
  change xs.length*(scaleList n).length≤n*(2*n) at f
  have f':n*(2*n)=2*(n*n):=by ac_rfl
  rw [f'] at f
  unfold coreSpace
  change _+_+_+_+_+(n+3)*(n+3)+9*(n+1)*(n+1)+4*9*(n+1)*(n+1)+xs.length*(scaleList n).length+
    3*((scaleList n).map fun K=>scheduledAt n K xs).sum+20*n≤_
  simp only [Nat.mul_assoc] at a b c d e ⊢
  change _≤119000*((n+3)*(n+3))
  omega

#print axioms reduced_stack_linear
#print axioms selector_scratch_bound
#print axioms source_core_space
end P2775Temporal.AFBridge

