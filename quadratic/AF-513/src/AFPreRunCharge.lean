import AFMachineBounds
import AFQuadraticTotal
namespace P2775Temporal.AFBridge
open P2775Temporal P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged

def inputKids {T:RootedTree} (G:Scan.Adj T) (u:Nat) :=
  (G.g u).filter (fun v=>decide (v≠T.root ∧ T.par v=u))

theorem input_kid_property {T:RootedTree} (G:Scan.Adj T) (u v:Nat) (vu:T.valid u)
    (h:v∈inputKids G u) :
    T.valid v ∧ v≠T.root ∧ T.par v=u := by
  have m:=List.mem_filter.mp h
  have edge: T.edge u v:=(G.edges u vu v).mp m.1
  have q:=of_decide_eq_true m.2
  exact ⟨edge.2.1,q⟩

theorem input_kids_nodup {T:RootedTree} (G:Scan.Adj T) (xs:List Nat)
    (nd:xs.Nodup) (sub:∀ u∈xs,T.valid u) :
    (xs.flatMap (inputKids G)).Nodup := by
  induction xs with
  | nil=>simp
  | cons u xs ih=>
    have h:=List.nodup_cons.mp nd
    have vu:=sub u (by simp)
    change (inputKids G u++xs.flatMap (inputKids G)).Nodup
    unfold List.Nodup
    apply List.pairwise_append.mpr
    refine ⟨List.filter_sublist.nodup (G.nd u vu),ih h.2 (by intro z zm;exact sub z (by simp [zm])),?_⟩
    intro a am b bm e
    subst b
    obtain ⟨v,vm,em⟩:=List.mem_flatMap.mp bm
    have p:=input_kid_property G u a vu am
    have q:=input_kid_property G v a (sub v (by simp [vm])) em
    exact h.1 (by rwa [←p.2.2,q.2.2])

theorem input_adj_degree_sum {T:RootedTree} (G:Scan.Adj T) :
    (T.vertices.map (fun u=>(G.g u).length)).sum≤2*T.vertices.length := by
  have h:∀ u∈T.vertices,(G.g u).length≤(inputKids G u).length+1:=by
    intro u um
    have x:=nodup_subset_le (G.g u) (inputKids G u++[T.par u]) (G.nd u um) (by
      intro v vm
      have e: T.edge u v:=(G.edges u um v).mp vm
      apply List.mem_append.mpr
      rcases e.2.2 with p|p
      · exact .inr (by simp [p.2])
      · exact .inl (List.mem_filter.mpr ⟨vm,decide_eq_true p⟩))
    simpa using x
  have a:=map_sum_mono T.vertices (fun u=>(G.g u).length) (fun u=>(inputKids G u).length+1) h
  rw [map_sum_add,sum_const] at a
  have b:=nodup_subset_le (T.vertices.flatMap (inputKids G)) T.vertices
    (input_kids_nodup G T.vertices T.nd (by intro u um;exact um))
    (by intro v vm
        obtain ⟨u,um,h⟩:=List.mem_flatMap.mp vm
        exact (input_kid_property G u v um h).1)
  rw [List.length_flatMap] at b
  omega

-- Accounting for reading all adjacency fields, copying them, deleting each
-- parent entry (one find and one erase/shift per nonroot), root DFS and
-- linear auxiliary vector creation, plus actual Directory zero-initialization.
def rootSetupCharge {T:RootedTree} (G:Scan.Adj T) :=
  (T.vertices.length+3)*(T.vertices.length+3)+
  20*T.vertices.length+8*(T.vertices.map (fun u=>(G.g u).length)).sum

theorem root_setup_bound {T:RootedTree} (G:Scan.Adj T):
    rootSetupCharge G≤37*(T.vertices.length+3)*(T.vertices.length+3) := by
  let n:=T.vertices.length
  have h:=input_adj_degree_sum G
  have h2:n≤(n+3)*(n+3):=by
    have q:=Nat.mul_le_mul (show n≤n+3 by omega) (show 1≤n+3 by omega)
    simpa using q
  unfold rootSetupCharge
  change (n+3)*(n+3)+20*n+8*(T.vertices.map fun u=>(G.g u).length).sum≤37*(n+3)*(n+3)
  rw [Nat.mul_assoc]
  omega

-- Full constructor (even when s ≠ t): each path station invokes side/order,
-- bounded by one scan of at most n vertices and 2n+1 range; each window merge
-- over at most n tokens and 6 neighbours. Deliberately loose rectangular
-- constructor charge; no need to exploit further disjointness.
def preRunCharge {T:RootedTree} (G:Scan.Adj T) :=
  rootSetupCharge G+100*T.vertices.length*(T.vertices.length+1)

theorem prerun_bound {T:RootedTree} (G:Scan.Adj T):
    preRunCharge G≤137*(T.vertices.length+3)*(T.vertices.length+3) := by
  let n:=T.vertices.length
  have a:=root_setup_bound G
  have h:=Nat.mul_le_mul (show n≤n+3 by omega) (show n+1≤n+3 by omega)
  have h':=Nat.mul_le_mul_left 100 h
  simp only [preRunCharge,Nat.mul_assoc]
  rw [Nat.mul_assoc] at a
  change rootSetupCharge G≤37*((n+3)*(n+3)) at a
  change rootSetupCharge G+100*(n*(n+1))≤137*((n+3)*(n+3))
  omega

theorem whole_model_charge_with_constructor {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout)
    (eq:s≠T.root→L.rows=rows T s A):
    resultSpec T ⟨s,A⟩ (AFStrictQuadratic.modeledAnswer G s A L) ∧
      preRunCharge G+AFStrictQuadratic.modeledCharge G s A L≤50000137*(T.vertices.length+3)*(T.vertices.length+3) := by
  have a:=AFStrictQuadratic.unified_result_charge G vs va ha nmax L eq
  have b:=prerun_bound G
  refine ⟨a.1,?_⟩
  have c:=a.2
  rw [Nat.mul_assoc] at b c ⊢
  omega

#print axioms input_kid_property
#print axioms input_kids_nodup
#print axioms input_adj_degree_sum
#print axioms root_setup_bound
#print axioms prerun_bound
#print axioms whole_model_charge_with_constructor
end P2775Temporal.AFBridge

