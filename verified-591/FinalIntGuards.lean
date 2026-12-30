import FinalIntPayment
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World} {x : Ticket}

theorem direct_before (j : Job T W) :
    let b := j.adj.sideDepths W.holes W.robot ++ [0]
    let p := cppPrefix b
    p.length≤1000 ∧ fits32 (p.length:Int) ∧
    ∀ i, i<p.length → ∃ v, p[i]?=some v ∧ fits32 (v:Int) ∧
      fits32 ((v:Int)+i) ∧ fits32 ((i:Int)+1) ∧ v+i<1000000000 := by
  intro b p
  have e := j.adj.base_perm j.vs j.ns j.ha
  have hi := j.hi
  have l : b.length≤999 := by
    unfold b
    rw [e.length_eq,List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by omega)
  have s : Small b 3999 := by
    refine ⟨by omega,?_⟩
    intro a m
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (e.mem_iff.mp m)
    have := dist_size T W.robot v
    omega
  have len : p.length=b.length+1 := by
    rw [show p=running (nearest id b) 0 from rfl,(running_spec _ _).1,(nearest_perm _ _).length_eq]
  unfold fits32
  refine ⟨by omega,by omega,?_⟩
  intro i a
  obtain ⟨v,h,k⟩ := all_prefix s i (by omega)
  exact ⟨v,h,by omega⟩
#print axioms direct_before

theorem grid_native (j : Job T W) (m : x∈tickets j) (r z : Pay) (B : Nat) :
    let t := x.2
    let q := paymentGrid (nativeBins j x) (t.h-1) t.base r z t.need
    gridCharge q (initWidth T W.robot W.holes) B (rows T W.robot W.holes)=actualGrid j B x r z ∧
    gridCharge q (initWidth T W.robot W.holes) B (rows T W.robot W.holes)≤gridWork T.vertices.length := by
  dsimp only
  rw [bins_eq j m]
  exact ⟨rfl,one_grid j B m r z⟩
#print axioms grid_native

theorem prefix_slots {l : List Nat} (h : Small l 3999) :
    let p := cppPrefix l
    p.length≤4000 ∧ ∀ i, i<p.length → p[i]?.getD 0≤7994001 ∧ fits32 ((i:Int)+1) := by
  intro p
  have e : p.length=l.length+1 := by
    rw [show p=running (nearest id l) 0 from rfl,(running_spec _ _).1,(nearest_perm _ _).length_eq]
  have := h.1
  refine ⟨by omega,?_⟩
  intro i hi
  obtain ⟨v,a,b⟩ := all_prefix h i (by omega)
  change p[i]?=some v at a
  rw [a]
  exact ⟨b,by unfold fits32; omega⟩
#print axioms prefix_slots

-- The outer test has no inner witness. Both statements permit failed tests.
theorem before_breaks (j : Job T W) (m : x∈tickets j) (r z : Pay) :
    let t := x.2
    let v := nativeBins j x
    let P := cppParking v (t.h-1) t.base r z
    let A := cppPrefix (cppRow v (t.h-1) r z true)
    let L := cppPrefix (cppRow v (t.h-1) r z false)
    let c := payFront r z
    A.length≤4000 ∧ L.length≤4000 ∧
    ∀ a, a<A.length →
      let u := P+(A[a]?.getD 0:Int)
      fits32 u ∧ fits32 (u+a) ∧ fits32 (u+a+c) ∧ fits32 ((a:Int)+1) ∧
      ∀ l, l<L.length →
        let w := u+(L[l]?.getD 0:Int)
        fits32 ((a:Int)+l) ∧ fits32 w ∧ fits32 (w+a) ∧ fits32 (w+a+l) ∧
        fits32 (w+a+l+c) ∧ fits32 ((l:Int)+1) ∧
        fits32 (w+lower (rows T W.robot W.holes) ⟨a,l,-(c:Int),t.need⟩) := by
  intro t v P A L c
  have h (b : Bool) : Small (cppRow v (t.h-1) r z b) 3999 := by
    unfold v; rw [bins_eq j m]
    have g := row_small j m r z b
    have := j.hi
    exact ⟨Nat.le_trans g.1 (by omega),g.2⟩
  have ha := prefix_slots (h true)
  have hl := prefix_slots (h false)
  have pa : A.length≤4000 := ha.1
  have pl : L.length≤4000 := hl.1
  have pc : c≤2 := by unfold c; cases r <;> cases z <;> decide
  have price : -2≤P ∧ P≤3012000 := by
    obtain ⟨_,_,_,_,_,lo,up,_⟩ := payment_steps j m r z
    exact ⟨lo,up⟩
  refine ⟨pa,pl,?_⟩
  intro a ax u
  have va : A[a]?.getD 0≤7994001 := (ha.2 a ax).1
  have hu : -2≤u ∧ u≤11006001 := by unfold u; omega
  refine ⟨by unfold fits32; omega,by unfold fits32; omega,by unfold fits32; omega,(ha.2 a ax).2,?_⟩
  intro l lx w
  have vl : L[l]?.getD 0≤7994001 := (hl.2 l lx).1
  let s : EntryState := ⟨a,l,-(c:Int),t.need⟩
  have lim : cut s≤8002 := by simp [cut,s]; omega
  have len := suffix_size (rows T W.robot W.holes)
  have cap := (capacity_totals j.vs j.va).1
  have := j.hi
  have low := Nat.le_trans (lower_bound_size (rows T W.robot W.holes) s)
    (Nat.mul_le_mul (show (rows T W.robot W.holes).length≤999 by omega) lim)
  unfold s at low
  unfold fits32 w
  omega
#print axioms before_breaks
end P2775Temporal.Scan.Phys
