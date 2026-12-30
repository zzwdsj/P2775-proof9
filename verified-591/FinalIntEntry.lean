import FinalIntWalk
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}

theorem ticket_fork (j : Job T W) {x : Ticket} (mem : x∈tickets j) :
    ArithmeticFork T W.robot W.holes x.2.need x.2.y x.2.h x.2.m x.2.g x.2.base := by
  obtain ⟨z,mz,m⟩ := List.mem_flatMap.mp mem
  rw [j.adj.counted_eq j.vs j.ns W.holes mz] at m
  have sub := (first_only (j.adj.seenKey W.holes) []
    ((j.adj.seeds W.robot).filter (probeGuard T W.robot W.holes))).1 mz
  have ms := (List.mem_filter.mp sub).1
  apply (seed_calls W.holes (j.adj.cover j.vs j.ns) x.2).mp
  refine List.mem_flatMap.mpr ⟨z,ms,?_⟩
  rw [← j.adj.ticket_map j.vs j.ns W.holes ms]
  exact List.mem_map.mpr ⟨x,m,rfl⟩
#print axioms ticket_fork

theorem ticket_base (j : Job T W) {x : Ticket} (mem : x∈tickets j) :
    0<x.2.h ∧ x.2.h≤999 ∧ x.1≤x.2.base ∧ x.2.base≤3003000 := by
  obtain ⟨_,_,_,e,lo,eq,_⟩ := (ticket_fork j mem).entry j.vs j.ns
  have ax := (e.axis j.vs j.ns j.va j.ha).1
  have cap := Nat.le_trans ax.bound (depth_size ax.vy)
  have := initial_size e cap
  have hi := j.hi
  have := Nat.mul_le_mul (show T.vertices.length≤999 by omega) (show T.vertices.length≤999 by omega)
  obtain ⟨z,mz,m⟩ := List.mem_flatMap.mp mem
  rw [j.adj.counted_eq j.vs j.ns W.holes mz] at m
  have := j.adj.ticket_bound z x m
  omega
#print axioms ticket_base

theorem grid_before (j : Job T W) {x : Ticket} (mem : x∈tickets j)
    {d a l : Nat} (hd : x.2.h=d+1) (r z : Pay) (ok : allowed T x.2.y (d+1) r z)
    (fit : admissible (forkDepths T W.holes x.2.y W.robot (d+1) x.2.m x.2.g) (d+1) r z a l)
    (width : a+l<initWidth T W.robot W.holes) :
    let v := forkDepths T W.holes x.2.y W.robot (d+1) x.2.m x.2.g
    let price := cppParking v d x.2.base r z
    let A := (cppPrefix (cppRow v d r z true))[a]?.getD 0
    let D := (cppPrefix (cppRow v d r z false))[l]?.getD 0
    let u : EntryState := ⟨a,l,-(payFront r z:Int),x.2.need⟩
    0≤price ∧ price+A+D+a+l+payFront r z≤30000000 ∧
    price+A+D+lower (rows T W.robot W.holes) u<1000000000 ∧
    fits32 (price+A+a+payFront r z) ∧ fits32 (price+A+D) := by
  intro v price A D u
  have f := ticket_fork j mem
  rw [hd] at f
  have bound := (capacity_totals j.vs j.va).1
  unfold initWidth at width
  have sm : u.a+u.l<T.vertices.length := by unfold u; dsimp; omega
  have off : ArithmeticOffer T W.robot W.holes u (entryPrice v (d+1) x.2.base r z a l) :=
    .inr ⟨_,_,_,_,_,_,_,f,ok,rfl,fit,rfl⟩
  have top := offer_size off j.vs j.ns j.va j.ha sm
  have eq : price+A+D+a+l+payFront r z=(entryPrice v (d+1) x.2.base r z a l:Int) :=
    cpp_price j.vs j.ns j.va j.ha f ok fit
  have pos : 0≤price := by
    unfold price
    rw [park_amount _ _ _ _ _ (pay_nonnegative j.vs j.ns j.va j.ha f ok fit.1)]
    omega
  have hi := j.hi
  have := Nat.mul_le_mul (show T.vertices.length≤999 by omega) (show T.vertices.length≤999 by omega)
  have len := suffix_size (rows T W.robot W.holes)
  have pay : payFront r z≤2 := by cases r <;> cases z <;> decide
  have cutlim : cut u≤1001 := by simp [cut,u]; omega
  have lb := Nat.le_trans (lower_bound_size _ u)
    (Nat.mul_le_mul (show (rows T W.robot W.holes).length≤999 by omega) cutlim)
  unfold fits32
  omega
#print axioms grid_before
end P2775Temporal.Scan.Phys
