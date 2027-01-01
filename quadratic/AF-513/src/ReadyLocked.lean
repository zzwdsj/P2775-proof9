import ReleaseArrays
namespace P2775Temporal
namespace Scan
open Pay

def pushed (d : Nat) (r z : Pay) (f : Bool) :=
  chooseRow f False [0] ++ chooseRow f (z≠NONE) (List.range' 1 d) ++
    ((if r=NONE then [] else chooseRow f (z≠NONE) [d+1]) ++
     (if z=NONE then [] else chooseRow f False [1]))

theorem pushed_perm (d : Nat) (r z : Pay) (f : Bool) (ok : z≠NONE → 0<d) :
    (relPrices (d+1) (payLayers (d+1) r z) f).Perm (pushed d r z f) := by
  unfold relPrices pushed
  dsimp only
  apply List.Perm.append
  · have p := chain_release d (payLayers (d+1) r z) f
    by_cases e : d=0
    · subst d
      simpa [chooseRow] using p
    have eq : d+1∈payLayers (d+1) r z ↔ z≠NONE := by
      by_cases hr : r=NONE <;> by_cases hz : z=NONE <;> simp [payLayers,Pay.on,hr,hz,e]
    simpa only [chooseRow,eq] using p
  · by_cases hr : r=NONE <;> by_cases hz : z=NONE <;> cases f <;>
      simp [payLayers,Pay.on,hr,hz,relFlag,chooseRow,List.filter_cons] <;>
      first | omega | (cases d <;> simp_all [List.filter_cons,relFlag,Nat.add_comm 1])
#print axioms pushed_perm

def cppRow (v : Bins) (d : Nat) (r z : Pay) (f : Bool) :=
  let k := payCounts r z
  (if f then (v.G.drop k.cg).map (·+d) ++ v.S.drop k.cs else []) ++
    (chooseRow f (r≠NONE ∨ z≠NONE) ((v.Y.drop k.cy).map (·+d)) ++ pushed d r z f)

theorem row_perm (v : Bins) (d : Nat) (r z : Pay) (f : Bool) (ok : z≠NONE → 0<d) :
    (priceRow v (d+1) r z f).Perm (cppRow v d r z f) := by
  have e : payLayers (d+1) r z≠[] ↔ r≠NONE ∨ z≠NONE := by
    by_cases hr : r=NONE <;> by_cases hz : z=NONE <;> simp [payLayers,Pay.on,hr,hz]
  simp only [priceRow,Bins.row,Bins.side,Bins.turn,Bins.shifted,Bins.after,
    Nat.add_sub_cancel,cppRow,chooseRow,e]
  exact (List.Perm.refl _).append ((List.Perm.refl _).append (pushed_perm d r z f ok))
#print axioms row_perm
end Scan
end P2775Temporal
