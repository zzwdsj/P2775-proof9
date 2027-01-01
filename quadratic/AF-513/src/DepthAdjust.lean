import PeerCollect
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

def ordered (l : List Nat) := nearest id l

theorem ordered_map {l d : List Nat} {f : Nat → Nat} (p : d.Perm (l.map f)) :
    ordered d=(nearest f l).map f := by
  apply List.Perm.eq_of_sorted (le:=fun a b : Nat => a≤b)
    (fun _ _ _ _ => Nat.le_antisymm) (nearest_order id d)
    (List.pairwise_map.mpr (nearest_order f l))
  exact ((nearest_perm id d).trans p).trans ((nearest_perm f l).map f).symm
#print axioms ordered_map

theorem ordered_perm {l d : List Nat} (p : d.Perm l) : ordered d=ordered l :=
  List.Perm.eq_of_sorted (le:=fun a b : Nat => a≤b) (fun _ _ _ _ => Nat.le_antisymm)
    (nearest_order id d) (nearest_order id l) (((nearest_perm id d).trans p).trans (nearest_perm id l).symm)
#print axioms ordered_perm

def cppAdjust (free occupied : List Nat) (m : Nat) : Nat × List Nat :=
  let out := (free.length:Int)-m
  if 0≤out then ((free.take out.toNat).sum,free.drop out.toNat)
  else
    let add := occupied.take (-out).toNat
    (add.sum,ordered (free++add))

theorem adjust_map {free occupied old blocked : List Nat} {f : Nat → Nat}
    (p : free.Perm (old.map f)) (q : occupied.Perm (blocked.map f)) (m : Nat) :
    cppAdjust (ordered free) (ordered occupied) m =
      ((adjustGroup f old blocked m).fee,(adjustGroup f old blocked m).holes.map f) := by
  rw [ordered_map p,ordered_map q]
  unfold cppAdjust adjustGroup
  simp only [List.length_map,(nearest_perm f old).length_eq]
  by_cases h : m≤old.length
  · rw [if_pos (by omega),if_pos h,show ((old.length:Int)-m).toNat=old.length-m by omega]
    simp [weight,List.map_take,List.map_drop]
  · rw [if_neg (by omega),if_neg h,show (-((old.length:Int)-m)).toNat=m-old.length by omega]
    simp only [weight,List.map_take,Prod.mk.injEq,true_and]
    apply ordered_map
    rw [List.map_append,List.map_take]
    exact List.Perm.append ((nearest_perm _ _).map _) (List.Perm.refl _)
#print axioms adjust_map
end Scan
end P2775Temporal
