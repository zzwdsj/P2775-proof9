import RushRearSafeRounds
import RushRearSafeMain
namespace P2775Temporal.Scan.FinalIntegration.RushRearSafe
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

inductive RootOp (I : InputTree) (A : Holes) : Op → Prop where
  | tree {e} : TreeOp I A e → RootOp I A e
  | sort (s) {v : List Nat} : v.length≤999 → Covers (fun x : Nat => Machine x) v →
      (ordered v).Perm v → RootOp I A (.sort s v (ordered v))

theorem roots (b : Board I W) (f : W.holes W.robot=true) (ne : W.robot≠I.t)
    (name : String) (u : Nat) (skip : Option Nat) (hu : u<I.n) (nu : u≠I.t) :
    Covers (RootOp I W.holes) (collectRoots (b.job f ne).adj W.holes name u skip) := by
  let j := b.job f ne
  let raw := fun H => ((j.adj.g u).filter (mask I.tree u skip)).flatMap
    fun v => j.adj.collect H I.tree.vertices.length v 1
  have vu := I.valid_iff.mpr hu
  have eq := (root_eq j name u skip vu nu).2.2.2
  have life := (root_life j name u skip vu nu).2
  have len : I.tree.vertices.length=I.n := List.length_range
  have hi := b.small
  have val (H : Holes) : Covers (fun x : Nat => Machine x) (raw H) := by
    intro x mx
    obtain ⟨v,mv,hx⟩ := List.mem_flatMap.mp mx
    obtain ⟨m,h⟩ := List.mem_filter.mp mv
    obtain ⟨vv,nv,_⟩ := (j.adj.kid vu nu).mp
      (List.mem_filter.mpr ⟨m,bne_iff_ne.mpr (of_decide_eq_true h).1⟩)
    have pos : 0<I.tree.dep v := by
      have := I.tree.depth_step v vv nv
      omega
    have := ((collect_safe j.adj j.hi H vv nv (k:=I.tree.vertices.length) (by omega)).2 x hx).1
    unfold Machine; omega
  have size0 : (raw (fun v => !W.holes v)).length≤999 := by
    unfold raw; rw [← eq]; exact Nat.le_trans life.1 (by omega)
  have size1 : (raw W.holes).length≤999 := by
    unfold raw; rw [← eq]; exact Nat.le_trans life.2.1 (by omega)
  unfold collectRoots
  refine cat.mpr ⟨many ?_,cons.mpr ⟨.tree (.test ..),cons.mpr ⟨.sort _ size0 (val _) (nearest_perm id _),
    cons.mpr ⟨.sort _ size1 (val _) (nearest_perm id _),nil⟩⟩⟩⟩
  intro v mv
  refine cat.mpr ⟨cat.mpr ⟨cons.mpr ⟨.tree (.test ..),nil⟩,?_⟩,?_⟩
  · split
    · exact cons.mpr ⟨.tree (.test ..),nil⟩
    · exact nil
  · split
    · have hv := (I.edge u hu v mv).1
      exact fun e me => .tree (collect_ops b (k:=I.tree.vertices.length) (d:=1) hv hu (by omega) e me)
    · exact nil

def Pass (j : Job T W) (a : ForwardTables) (d : StageData) :=
  let M := entryWidth j a
  let base := j.adj.sideDepths W.holes W.robot++[0]
  let r := j.attempt d.1 d.2
  M=initWidth T W.robot W.holes ∧ Machine d.2 ∧
  Machine (6*(T.vertices.length:Int)) ∧ Machine (24*(T.vertices.length:Int)) ∧
  Machine (retryBudget T.vertices.length r.1) ∧
  (d.2<infCost → 80≤a.n) ∧
  Covers (Buf (fun _ _ => False)) (prefixOps "p" base) ∧
  (∀ l∈List.range (cppPrefix base).length, Index l (cppPrefix base).length ∧
    Covers (OfferStep M (a.count holes 1) a.D)
      (offer M (a.count holes 1) d.2 (⟨0,l,0,false⟩,(cppPrefix base)[l]?.getD 0+l))) ∧
  (∀ t∈initStates M, Index (initId M t) (6*M*M)) ∧
  (∀ f m, (f,m)∈attemptsM j a → (mTest f m).2=true →
    Covers (Buf (PairVec f.b m)) (both f.b m (f.remain m).toNat (candidate f m).1).1) ∧
  (∀ p q probe x, sections j a M d.2=p++.call probe x::q →
    let start := issue M (p.flatMap (eraseSection j a M d.2)) (fun _ => infCost)
    let pay := payPairs j.adj W.robot W.holes a M d.2 probe x
    (∃ h t : Log, h.length=4 ∧ bodyLog j a zeroed d=h++start.1++(issue M pay start.2).1++t) ∧
    x.1≤d.2 ∧ ∀ r z, PairChecked j a d.2 x r z)

theorem pass_safe (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (hd : a.D<1000) {d : StageData} (md : d∈roundsUsed j) : Pass j a d := by
  unfold Pass
  intro M base r
  have len := (j.adj.base_perm j.vs j.ns j.ha).length_eq
  rw [List.length_append,List.length_map] at len
  change (j.adj.sideDepths W.holes W.robot).length+1=(rearPoints T W.robot W.holes).length at len
  have eq : M=initWidth T W.robot W.holes := by unfold M entryWidth; rw [u.counts,len]; rfl
  have hi := j.hi
  have totals := capacity_totals j.vs j.va
  have width : M≤999 := by rw [eq]; unfold initWidth; omega
  have sz := Nat.mul_le_mul (show 6*M≤5994 by omega) width
  have H : a.count holes 1≤999 := by rw [u.counts]; omega
  have budget := stage_bound j md
  unfold infCost at budget
  obtain ⟨_,_,pref,sums⟩ := direct_safe j
  refine ⟨eq,by unfold Machine; omega,by unfold Machine; omega,by unfold Machine; omega,
    by unfold Machine retryBudget infCost; split <;> first | omega | (split <;> omega),
    allocated j u md,prefix_ops _ pref,?_,?_,?_,?_⟩
  · intro l ml
    have lt := (pref.2 l ml).2.1
    have v := (sums l ml).1
    unfold base at *
    exact ⟨(pref.2 l ml).1,offer_ops width (by omega) H (by change 0≤3999; decide)
      (by change l≤_; omega) (by change (-2:Int)≤0 ∧ (0:Int)≤0; decide) (by dsimp only; omega) _⟩
  · intro t mt
    have := P2775Temporal.Scan.init_slots (init_scan.mp mt)
    unfold Index; omega
  · intro f m h ok
    exact ((attempt_ops j u h d.2).2.2.2 ok).2.2.2.2.2.2.2
  · intro p q probe x cut start pay
    obtain ⟨mx,paid,_⟩ := section_cut j u d.2 p q probe x cut
    exact ⟨((fork_scope_steps j u d).2 p q probe x cut).1,paid,pair_checked j u hd md mx⟩

def Rear (b : Board I W) (es : Log) (v : Int) (out : String) :=
  Entry b es v out ∧ InputSafe I W ∧ Safety b ∧
  ∀ f : W.holes W.robot=true, (line I W).all W.holes=false →
    ∃ ne : W.robot≠I.t, let j := b.job f ne
      let a := tab I W
      es=firstLog I W++setup I (line I W) W.holes++
        flattenRounds (chunks j a zeroed (roundsUsed j))++[.output v out] ∧
      (∀ d∈roundsUsed j, Pass j a d) ∧
      (∀ name u skip, u<I.n → u≠I.t → Covers (RootOp I W.holes)
        (collectRoots j.adj W.holes name u skip))

theorem rear (b : Board I W) {es v out} (run : Executes b zeroed es v out) : Rear b es v out := by
  refine ⟨entry b run,input_safe b,safety b,?_⟩
  intro f bad
  obtain ⟨ne,e,_⟩ := enter_job b zeroed f bad
  have u : Located (tab I W) I.tree.vertices.length 1 (rows I.tree W.robot W.holes) :=
    I.located b.start (I.path_spec b.start) W.holes
  have h : (tab I W).D<1000 := Nat.lt_trans (I.route_size b.start) b.small
  refine ⟨ne,?_,fun _ m => pass_safe (b.job f ne) u h m,roots b f ne⟩
  rw [run.2.1,e,← (driver_cut (b.job f ne) u zeroed).1]
  rfl

theorem verified (b : Board I W) :
    ∃ es v out, Executes b zeroed es v out ∧ ExtendedAudit b es v out ∧
      RunAudit b es v out ∧ Rear b es v out := by
  obtain ⟨es,v,out,run,ext,audit,_⟩ := verified_owners b
  exact ⟨es,v,out,run,ext,audit,rear b run⟩

#print axioms roots
#print axioms pass_safe
#print axioms rear
#print axioms verified
end P2775Temporal.Scan.FinalIntegration.RushRearSafe
