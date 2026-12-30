import SafeFinalEntry
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local

variable {T : RootedTree} {W : World} {a : ForwardTables}

def GridSafe (a : ForwardTables) (rs : List Layer) (M : Nat) (q : Grid) :=
  PrefixOK q.ready ∧ PrefixOK q.locked ∧ q.price+q.c ≤ 3011000 ∧
  ∀ i ∈ q.as,
    let u := q.price+(cppPrefix q.ready)[i]?.getD 0
    u ≤ 11005000 ∧ u+i ≤ 11009000 ∧ u+i+q.c ≤ 11009002 ∧
    ∀ l ∈ q.ls, i+l ≤ 7998 ∧ q.val i l ≤ 20000000 ∧
      (q.item i l).2 ≤ 20008000 ∧
      (i+l<M → (∀ c∈operands 0 (q.item i l).1, LBCell.valid a c) ∧
        q.val i l+lower rs (q.item i l).1 < infCost ∧
        addr M M (2*q.c+q.need.toNat) i l < 6*M*M)

theorem grid_safe (j : Job T W) (loc : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {x : Ticket} (mem : x∈tickets j) {d : Nat} (hd : x.2.h=d+1)
    (r z : Pay) (ok : allowed T x.2.y (d+1) r z)
    (fit : (forkDepths T W.holes x.2.y W.robot (d+1) x.2.m x.2.g).fits (payCounts r z)) :
    let v := forkDepths T W.holes x.2.y W.robot (d+1) x.2.m x.2.g
    GridSafe a (rows T W.robot W.holes) (initWidth T W.robot W.holes)
      (paymentGrid v d x.2.base r z x.2.need) := by
  intro v
  let q := paymentGrid v d x.2.base r z x.2.need
  have hp := ticket_pay j mem hd r z ok fit
  have price : q.price ≤ 3010998 := by
    have e : cppParking v d x.2.base r z ≤ 3010998 := hp.2.2.2.2.2.2.2.2.2.1
    change (cppParking v d x.2.base r z).toNat ≤ _
    omega
  have c : q.c ≤ 2 := (counters r z).2.2.2.2.2.1
  have hi := j.hi
  have two : 2 ≤ T.vertices.length := distinct_length (l:=[W.robot,T.root])
    (by simp [j.ns]) (by simp [show W.robot∈T.vertices from j.vs,T.root_mem])
  have p (b : Bool) : PrefixOK (cppRow v d r z b) := by
    have h := row_small j mem r z b
    dsimp only at h
    rw [hd,Nat.add_sub_cancel] at h
    exact prefix_ok ⟨Nat.le_trans h.1 (by omega),h.2⟩
  have A : PrefixOK q.ready := p true
  have L : PrefixOK q.locked := p false
  change GridSafe _ _ _ q
  refine ⟨A,L,by omega,?_⟩
  intro i mi
  obtain ⟨_,ii,u,eu,hu⟩ := A.2 i mi
  dsimp only
  rw [eu,Option.getD_some]
  refine ⟨by omega,by omega,by omega,?_⟩
  intro l ml
  obtain ⟨_,ll,w,ew,hw⟩ := L.2 l ml
  have val : q.val i l ≤ 20000000 := by
    rw [Grid.val,eu,ew,Option.getD_some,Option.getD_some]; omega
  refine ⟨by omega,val,by simp only [Grid.item]; omega,?_⟩
  intro width
  have cap := (capacity_totals j.vs j.va).1
  unfold initWidth at width
  have col : CppColumns T.vertices.length (q.item i l).1 := by
    simp only [CppColumns,right,left,Grid.item]; omega
  have lb := Nat.le_trans (lower_bound_size (rows T W.robot W.holes) (q.item i l).1)
    (Nat.mul_le_mul (show (rows T W.robot W.holes).length ≤ 999 by
      have := suffix_size (rows T W.robot W.holes); omega)
      (show cut (q.item i l).1 ≤ 1001 by simp only [Grid.item,cut]; omega))
  exact ⟨(loc.operands_ok col).1,by unfold infCost; omega,
    init_safe c q.need (by unfold initWidth; omega) (by unfold initWidth; omega)⟩
#print axioms grid_safe
end P2775Temporal.Scan.Phys
