import ForkLayout
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

def branchVertices (T : RootedTree) (u y : Nat) := T.vertices.filter (limb T u y)

structure ChildList (T : RootedTree) (u : Nat) (xs : List Nat) : Prop where
  valid : T.valid u
  nd : xs.Nodup
  edge : ∀ y∈xs, T.cutTree.edge u y

theorem ChildList.separate (g : ChildList T u xs) (F : Nat → List Nat)
    (nd : ∀ y∈xs, (F y).Nodup)
    (sub : ∀ y∈xs, F y ⊆ branchVertices T u y) :
    (xs.flatMap F).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨nd,?_⟩
  suffices ∀ l : List Nat, l ⊆ xs → l.Nodup →
      l.Pairwise (fun y z => ∀ x∈F y, ∀ w∈F z, x≠w) from
    this xs (fun _ m => m) g.nd
  intro l
  induction l with
  | nil => intros; exact .nil
  | cons y l ih =>
    intro inc un
    obtain ⟨no,tail⟩ := List.nodup_cons.mp un
    refine .cons ?_ (ih (fun _ m => inc (.tail _ m)) tail)
    intro z mz x mx w mw eq
    subst w
    have my := inc (.head _)
    have mz' := inc (.tail _ mz)
    have ey := g.edge _ my
    have ez := g.edge _ mz'
    exact branch_disjoint T.cutTree.compatible ey.2.2 ez.2.2
      (sep_valid (T:=T.cutTree) ey.2.1 ez.2.1 (by rintro rfl; contradiction)) x
      (limb_true.mp (List.mem_filter.mp (sub _ my mx)).2)
      (limb_true.mp (List.mem_filter.mp (sub _ mz' mw)).2)
#print axioms ChildList.separate

theorem ChildList.one_fork (g : ChildList T u xs) :
    (xs.flatMap (branchVertices T u)).Nodup :=
  g.separate _ (fun _ _ => List.filter_sublist.nodup T.nd) (fun _ _ _ m => m)
#print axioms ChildList.one_fork

theorem deep_inside {l path : List Nat} {y : Nat} (d : Deep T s l u)
    (v : ∀ z∈s::(l++[u,y]), T.valid z) (head : l++[u,y]=a::path)
    (cy : Child T.par T.root u y) :
    branchVertices T u y ⊆ branchVertices T s a := by
  intro x mx
  obtain ⟨vx,hx⟩ := List.mem_filter.mp mx
  have := (d.layout v head cy).branch x hx
  exact List.mem_filter.mpr ⟨vx,(Bool.and_eq_true _ _).mp this |>.1⟩
#print axioms deep_inside
end Scan
end P2775Temporal
