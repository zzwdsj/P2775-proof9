import ForkVisits
import RearVolume
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

theorem branch_volume (g : ChildList T u xs) :
    xs.length≤(xs.map (fun y => T.vertices.countP (limb T u y))).sum ∧
    (xs.map (fun y => T.vertices.countP (limb T u y))).sum=
      (xs.flatMap (branchVertices T u)).length := by
  have each (y) (m : y∈xs) : 0<T.vertices.countP (limb T u y) :=
    List.countP_pos_iff.mpr ⟨y,(g.edge y m).2.1,limb_true.mpr (branch_self (g.edge y m).2.2)⟩
  clear g
  induction xs with
  | nil => simp
  | cons y l ih =>
    obtain ⟨lo,eq⟩ := ih (fun z h => each z (.tail _ h))
    have := each y (.head _)
    simp only [List.length_cons,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    exact ⟨by omega,by rw [eq,List.countP_eq_length_filter]; rfl⟩
#print axioms branch_volume

def visitsAt (T : RootedTree) (u : Nat) (ys : List Nat) :=
  (ys.map (fun y => T.vertices.countP (limb T u y))).sum

theorem all_forks (g : ChildList T s xs) (fork : Nat → Nat) (kids : Nat → List Nat)
    (good : ∀ a∈xs, ChildList T (fork a) (kids a))
    (inside : ∀ a∈xs, ∀ y∈kids a, branchVertices T (fork a) y ⊆ branchVertices T s a) :
    let shallow := visitsAt T s xs
    let deep := (xs.map (fun a => visitsAt T (fork a) (kids a))).sum
    2+xs.length≤3*T.vertices.length ∧
    2*xs.length+(xs.flatMap kids).length≤2*shallow+deep ∧
    2*shallow+deep≤3*T.vertices.length := by
  intro shallow deep
  let F := fun a => (kids a).flatMap (branchVertices T (fork a))
  have sub : ∀ a∈xs, F a ⊆ branchVertices T s a := by
    intro a ha x hx
    obtain ⟨y,hy,m⟩ := List.mem_flatMap.mp hx
    exact inside a ha y hy m
  have nd := g.separate F (fun a ha => (good a ha).one_fork) sub
  have top := distinct_length g.one_fork (w:=T.vertices) (by
    intro x m
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp m
    exact (List.mem_filter.mp h).1)
  have bot := distinct_length nd (w:=T.vertices) (by
    intro x m
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp m
    exact (List.mem_filter.mp (sub a ha h)).1)
  have aux (l : List Nat) (inc : l ⊆ xs) :
      (l.flatMap kids).length≤(l.map (fun a => visitsAt T (fork a) (kids a))).sum ∧
      (l.map (fun a => visitsAt T (fork a) (kids a))).sum=(l.flatMap F).length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨lo,eq⟩ := ih (fun _ m => inc (.tail _ m))
      obtain ⟨left,right⟩ := branch_volume (good a (inc (.head _)))
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      exact ⟨Nat.add_le_add left lo,by rw [eq]; unfold visitsAt; rw [right]⟩
  have b : (xs.flatMap kids).length≤deep ∧ deep=(xs.flatMap F).length := aux xs (fun _ m => m)
  have c : xs.length≤shallow ∧ shallow=(xs.flatMap (branchVertices T s)).length := branch_volume g
  have := List.length_pos_of_mem T.root_mem
  omega
#print axioms all_forks
end Scan
end P2775Temporal
