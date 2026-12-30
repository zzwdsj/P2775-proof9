import FinalBillSignature
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World} {x : Ticket}

def nativeBins (j : Job T W) (x : Ticket) :=
  let t := x.2
  let a := (j.adj.vectors W.holes (ascent T t.y 1) t.y).adjust t.m t.g
  Bins.mk a.2.1 (j.adj.otherDepths W.holes W.robot t.y (t.h-1)) a.2.2

theorem bins_eq (j : Job T W) (m : x∈tickets j) :
    nativeBins j x=forkDepths T W.holes x.2.y W.robot x.2.h x.2.m x.2.g := by
  have f := ticket_fork j m
  have p := (ticket_base j m).1
  unfold nativeBins
  dsimp only
  generalize x.2.h=h at f p ⊢
  cases h with
  | zero => omega
  | succ d =>
    obtain ⟨_,_,_,e,_,_,ch⟩ := f.entry j.vs j.ns
    have eq := (j.adj.actual_bins (e.axis j.vs j.ns j.va j.ha).1 ch).2
    -- The same height is used by otherDepths and by the arithmetic model.
    exact eq
#print axioms bins_eq

theorem take_depth (j : Job T W) (l : List Nat) (u i : Nat) (h : i≤2) :
    (((l.map (T.cutTree.distance u)).take i).sum)≤1998 := by
  rw [← List.map_take]
  have b := weighted_size (l.take i) _ (dist_size T u)
  have c := Nat.mul_le_mul (show (l.take i).length≤2 by simp; omega)
    (show T.vertices.length≤999 by have := j.hi; omega)
  exact Nat.le_trans b c
#print axioms take_depth

def startPrice (base : Nat) (r z : Pay) : Int :=
  (base:Int)+2*((if r=Pay.NONE then 0 else 1)+(if z=Pay.NONE then 0 else 1))

-- Independent cut points include all intermediate states of the three loops.
theorem payment_steps (j : Job T W) (m : x∈tickets j) (r z : Pay) :
    let v := nativeBins j x
    let d := x.2.h-1
    let k := payCounts r z
    let cost := fun i s y => startPrice x.2.base r z +
      ((v.G.take i).sum:Int)+(v.S.take s).sum+(v.Y.take y).sum
    let price := cppParking v d x.2.base r z
    (∀ i s y, i≤k.cg → s≤k.cs → y≤k.cy → 0≤cost i s y ∧ cost i s y≤3010000) ∧
    fits32 (payU d r) ∧ fits32 (payS d z) ∧ fits32 (payU d r+payS d z) ∧
    price=cost k.cg k.cs k.cy+(payU d r+payS d z) ∧
    -2≤price ∧ price≤3012000 ∧ fits32 (price+payFront r z) := by
  intro v d k cost price
  have b := ticket_base j m
  have hd : d≤999 := by unfold d; omega
  have ks : k.cg≤2 ∧ k.cs≤2 ∧ k.cy≤2 ∧ payFront r z≤2 := by
    unfold k; cases r <;> cases z <;> decide
  have st : 0≤startPrice x.2.base r z ∧ startPrice x.2.base r z≤3003004 := by
    unfold startPrice; split <;> split <;> omega
  have loop : ∀ i s y, i≤k.cg → s≤k.cs → y≤k.cy → 0≤cost i s y ∧ cost i s y≤3010000 := by
    intro i s y hi hs hy
    have g : (v.G.take i).sum≤1998 := by
      unfold v; rw [bins_eq j m]; exact take_depth j _ _ i (by omega)
    have a : (v.S.take s).sum≤1998 := by
      unfold v; rw [bins_eq j m]; exact take_depth j _ _ s (by omega)
    have c : (v.Y.take y).sum≤1998 := by
      unfold v; rw [bins_eq j m]; exact take_depth j _ _ y (by omega)
    unfold cost; omega
  have u : -1≤payU d r ∧ payU d r≤1000 := by cases r <;> simp [payU] <;> omega
  have w : -1≤payS d z ∧ payS d z≤1000 := by cases z <;> simp [payS] <;> omega
  have eq : price=cost k.cg k.cs k.cy+(payU d r+payS d z) := by
    simp only [price,cppParking,cost,startPrice,k,Bins.prefixSum,Int.natCast_add]
    omega
  have := loop _ _ _ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  unfold fits32
  refine ⟨loop,?_,?_,?_,eq,?_,?_,?_⟩ <;> omega
#print axioms payment_steps
end P2775Temporal.Scan.Phys
