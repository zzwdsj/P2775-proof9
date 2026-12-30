import SafeFinalGrid
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local

variable {T : RootedTree} {W : World} {a : ForwardTables}

def PaymentSafe (j : Job T W) (a : ForwardTables) (x : Ticket) :=
  let t := x.2
  let d := t.h-1
  let b := j.adj.vectors W.holes (ascent T t.y 1) t.y
  let other := j.adj.otherSize W.holes W.robot t.y d
  let adj := b.adjust t.m t.g
  let v := Bins.mk adj.2.1 (j.adj.otherDepths W.holes W.robot t.y d) adj.2.2
  x.1 ≤ t.base ∧ t.base ≤ 3003000 ∧ d ≤ 999 ∧ b.sizeG ≤ 999 ∧ other ≤ 999 ∧
  DepthVec v.G 999 ∧ DepthVec v.S 999 ∧ DepthVec v.Y 999 ∧
  ∀ r z : Pay, code r < 5 ∧ code z < 5 ∧
    (cppAllowed b.sizeG other d r z → v.fits (payCounts r z) →
      PaySafe v d t.base r z ∧
      GridSafe a (rows T W.robot W.holes) (initWidth T W.robot W.holes)
        (paymentGrid v d t.base r z t.need))

theorem actual_pay (j : Job T W) (loc : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {x : Ticket} (mem : x∈tickets j) : PaymentSafe j a x := by
  obtain ⟨pos,hi,le,cap⟩ := ticket_base j mem
  let d := x.2.h-1
  have hd : x.2.h=d+1 := by unfold d; omega
  have f := ticket_fork j mem
  have v := ticket_bins j mem
  dsimp only at v
  rw [hd] at f v
  obtain ⟨_,_,_,e,_,_,ch⟩ := f.entry j.vs j.ns
  have ax := (e.axis j.vs j.ns j.va j.ha).1
  have eq := (j.adj.actual_bins ax ch).2
  have n := j.hi
  have side : j.adj.otherSize W.holes W.robot x.2.y d ≤ 999 := by
    by_cases h : 0<d
    · rw [j.adj.other_size W.holes ax h]
      exact Nat.le_trans List.countP_le_length (by omega)
    · simp [Adj.otherSize,show d=0 by omega]
  simp only [PaymentSafe,hd,Nat.add_sub_cancel,eq]
  rw [← eq] at v
  refine ⟨le,cap,by omega,?_,side,v.1,v.2.1,v.2.2,?_⟩
  · rw [j.adj.peer_size W.holes ax]
    exact Nat.le_trans List.countP_le_length (by omega)
  intro r z
  refine ⟨(counters r z).1,(counters r z).2.1,?_⟩
  intro ok fit
  have allow := (j.adj.allowed_spec W.holes ax r z).mp ok
  exact ⟨ticket_pay j mem hd r z allow fit,grid_safe j loc mem hd r z allow fit⟩
#print axioms actual_pay

theorem chain_prefix (A : Holes) (xs : List Nat) (len : xs.length ≤ 999) (k : Nat) :
    let q := countChain A (xs.take k)
    q.d ≤ 999 ∧ q.blocked ≤ q.d ∧ q.total ≤ q.blocked*q.d ∧
    q.blocked*q.d ≤ 998001 ∧ Machine ((q.blocked:Int)*q.d-q.total) ∧
    (q.blocked:Int)*q.d-q.total = q.cost ∧
    q.d+1 ≤ 1000 ∧ q.blocked+1 ≤ 1000 ∧ q.total+(q.d+1) ≤ 999001 := by
  intro q
  obtain ⟨e,b,h⟩ := chain_limits A (xs.take k)
  have l : q.d ≤ 999 := by unfold q; rw [e,List.length_take]; omega
  change q.blocked ≤ q.d at b
  change q.total ≤ q.blocked*q.d at h
  have u := Nat.mul_le_mul (Nat.le_trans b l) l
  refine ⟨l,b,h,u,?_,?_,by omega,by omega,by omega⟩
  · rw [← Int.natCast_mul]; unfold Machine; omega
  · rw [ChainStats.cost,Int.ofNat_sub h,Int.natCast_mul]
#print axioms chain_prefix

def SeedSafe (j : Job T W) (z : Seed) :=
  let b := seedVectors j z
  match z with
  | .child _ | .probe _ => ForkSafe b 0
  | .deep l u _ =>
    let q := countChain W.holes (l++[u])
    ForkSafe b q.blocked ∧ q.d ≤ 999 ∧ q.cost ≤ 998001 ∧
      q.blocked*q.d ≤ 998001 ∧ (q.blocked:Int)*q.d-q.total=q.cost

theorem actual_seed (j : Job T W) {z : Seed} (m : z∈j.adj.seeds W.robot) : SeedSafe j z := by
  have zero : ForkSafe (seedVectors j z) 0 := by
    have h := seed_safe j m (fun _ => false)
    simpa [blockedCount,volume] using h
  cases (j.adj.cover j.vs j.ns z).mp m with
  | child | probe => exact zero
  | @deep l u y a r d _ _ w _ =>
    have vv := P2775Tree.Walk.valid_vertices w j.vs
    have sub : ∀ x∈W.robot::(l++[u]), T.valid x := by
      intro x mx
      apply vv
      simp at mx ⊢
      exact mx.imp_right (fun g => g.imp_right (fun k => Or.inl k))
    obtain ⟨b,c⟩ := chain_values W.holes d sub
    obtain ⟨lo,_,_,cap,e⟩ := chain_int W.holes d sub j.hi
    simp only [SeedSafe]
    exact ⟨b.symm ▸ seed_safe j m (chainRegion l u),by omega,
      Nat.le_trans (Nat.sub_le _ _) cap,cap,e.trans (congrArg Int.ofNat c.symm)⟩
#print axioms actual_seed
end P2775Temporal.Scan.Phys

