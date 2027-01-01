import AFParamTotal
import StaticRankArray
namespace AFParamPeakEntry
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFParameterArms
variable {T:RootedTree}

def gridWords (lim:Nat):Nat:=((List.range (lim+1)).map fun l=>6*(lim-l+1)).sum

theorem grid_bound (lim C:Nat) (h:lim≤C):gridWords lim≤6*((C+1)*(C+1)):=by
  unfold gridWords
  have q:=map_sum_mono (List.range (lim+1)) (fun l=>6*(lim-l+1)) (fun _=>6*(C+1)) (fun l _=>Nat.mul_le_mul_left 6 (by omega))
  rw [sum_const,List.length_range] at q
  calc
    _≤6*(C+1)*(lim+1):=by simpa [Nat.mul_comm] using q
    _≤6*(C+1)*(C+1):=Nat.mul_le_mul_left _ (by omega)
    _=_:=by ac_rfl

-- Exact logical payload of a static prefix window never exceeds its
-- constructor work; each prefix is one 64-bit value (2 logical words).
theorem rank_cells {X:Type} (good:X→Bool) (w:X→Nat) (xs:List X) (L R:Nat)
    (hl:L≤R) (hr:R≤(xs.filter good).length):
    2*(StaticRankArray.window good w xs L R).length≤2*StaticPoolBounds.buildWork good xs L R:=by
  rw [StaticRankArray.window_length good w xs L R hl hr]
  unfold StaticPoolBounds.buildWork
  omega

-- ShortPrices is a prefix-sum array on a list cut to lim; its payload
-- contains exactly one leading base plus one item per retained rank.
theorem prefix_cells {X:Type} (w:X→Nat) (base:Nat) (xs:List X) (lim:Nat):
    (StaticRankArray.allSums w base (xs.take lim)).length≤lim+1:=by
  rw [StaticRankArray.sums_length,List.length_take]
  omega

theorem filter_complement_count (A:Nat→Bool) (xs:List Nat):
    (xs.filter A).length+(xs.filter fun x=>!A x).length=xs.length:=by
  induction xs with
  | nil=>rfl
  | cons v vs ih=>cases h:A v <;> simp [h,ih] <;> omega

-- Actual child-depth columns, both signed colors together, contain each
-- strict descendant once. This is source geometry, not a width premise.
theorem column_count (G:Scan.Adj T) (A:Holes) {u:Nat}
    (vu:T.valid u) (nu:u≠T.root):
    (column G A u).length+(column G (fun x=>!A x) u).length≤T.vertices.length:=by
  let n:=T.vertices.length
  let ys:=G.kids u
  have h:=G.dfs_spec vu nu (n:=n+1) (by omega)
  have all:(G.dfs (n+1) u).length≤n:=distinct_length h.1 (fun x m=>(h.2 x|>.mp m).1)
  change (u::ys.flatMap (G.dfs n)).length≤n at all
  have counts:∀ y∈ys,(G.collect A n y 1).length+(G.collect (fun x=>!A x) n y 1).length=(G.dfs n y).length:=by
    intro y ym
    obtain ⟨vy,cy⟩:=(G.kid vu nu).mp ym
    have h:=T.depth_step y vy cy.1
    rw [G.collect_spec A 1 vy cy.1 (by omega),G.collect_spec (fun x=>!A x) 1 vy cy.1 (by omega)]
    simp only [List.length_map]
    exact filter_complement_count A _
  have pm:=List.mergeSort_perm (AFParameterArms.tagged G A u) (fun x y=>decide (x.2≤y.2))
  have qm:=List.mergeSort_perm (AFParameterArms.tagged G (fun x=>!A x) u) (fun x y=>decide (x.2≤y.2))
  unfold column
  rw [pm.length_eq,qm.length_eq]
  unfold AFParameterArms.tagged
  rw [List.length_flatMap,List.length_flatMap]
  simp only [List.length_map]
  simp only [List.length_cons,List.length_flatMap] at all
  have z:ys.map (fun y=>(G.collect A n y 1).length+(G.collect (fun x=>!A x) n y 1).length)=ys.map (fun y=>(G.dfs n y).length):=by
    apply List.map_congr_left
    exact counts
  have q:=map_sum_add ys (fun y=>(G.collect A n y 1).length) (fun y=>(G.collect (fun x=>!A x) n y 1).length)
  rw [z] at q
  change (ys.map (fun y=>(G.collect A n y 1).length)).sum+
    (ys.map (fun y=>(G.collect (fun x=>!A x) n y 1).length)).sum≤n
  omega

-- Conservative simultaneous resident count: charge all nonempty A/Y
-- rows across real fork inputs and both root/deep headers; window arrays
-- are charged by their (proved) real constructor ledger.  Local signed
-- columns, visit scratch, merged pools and two nesting levels fit the
-- explicit linear allowance; no depth of recursive enterBound calls.
def ayWords (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat):Nat:=
  2*(C+1)*(actualInputs G s A).length+6*(T.vertices.length+2)

def entryWorkspace (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat):Nat:=
  gridWords C+ayWords G s A C+2*AFParameterFinalCharge.entryParameter G A s C+
  200*(T.vertices.length+3)+100*(C+3)

theorem entry_workspace (G:Scan.Adj T) {s:Nat} {A:Holes} (vs:T.valid s) (ns:s≠T.root)
    (C:Nat) (hc:C≤T.vertices.length):
    entryWorkspace G s A C≤10000*((T.vertices.length+3)*(C+3)):=by
  let N:=T.vertices.length
  have m:=all_input_count G (A:=A) vs ns
  have a:=Nat.mul_le_mul_left (2*(C+1)) m
  have q:2*(C+1)*(3*N)=6*(N*(C+1)):=by rw [show 6=2*3 by decide];ac_rfl
  change 2*(C+1)*(actualInputs G s A).length≤2*(C+1)*(3*N) at a
  rw [q] at a
  have e:=AFParameterFinalCharge.entry_parameter_bound G A vs ns C hc
  have g:=grid_bound C C (by omega)
  have u:(N+1)*(C+1)≤(N+3)*(C+3):=Nat.mul_le_mul (by omega) (by omega)
  have w:N*(C+1)≤(N+3)*(C+3):=Nat.mul_le_mul (by omega) (by omega)
  have v:(C+1)*(C+1)≤(N+3)*(C+3):=Nat.mul_le_mul (by omega) (by omega)
  have nle:N+3≤(N+3)*(C+3):=by simpa using Nat.mul_le_mul_left (N+3) (show 1≤C+3 by omega)
  have cle:C+3≤(N+3)*(C+3):=by simpa using Nat.mul_le_mul_right (C+3) (show 1≤N+3 by omega)
  change AFParameterFinalCharge.entryParameter G A s C≤4700*((N+1)*(C+1)) at e
  unfold entryWorkspace ayWords
  change gridWords C+(2*(C+1)*(actualInputs G s A).length+6*(N+2))+2*AFParameterFinalCharge.entryParameter G A s C+200*(N+3)+100*(C+3)≤10000*((N+3)*(C+3))
  omega

#print axioms grid_bound
#print axioms rank_cells
#print axioms prefix_cells
#print axioms column_count
#print axioms entry_workspace
end AFParamPeakEntry

