import InputTree
import EdgePartition
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Trace

variable (I : InputTree) {u v : Nat}

noncomputable def InputTree.parent (u : Nat) := (I.route u).headD I.t

theorem InputTree.step (h : u<I.n) (ne : u≠I.t) :
    I.parent u∈I.g u ∧ I.parent u<I.n ∧ I.route u=I.parent u::I.route (I.parent u) := by
  cases e : I.route u with
  | nil =>
    have w := (I.simple h).1
    rw [e] at w
    cases w
    exact False.elim (ne rfl)
  | cons v l =>
    obtain ⟨a,b,c⟩ := I.tail h e
    simpa [InputTree.parent,e,c] using And.intro a b
#print axioms InputTree.step

noncomputable def InputTree.tree : RootedTree where
  vertices := List.range I.n
  nd := List.nodup_range
  root := I.t
  root_mem := List.mem_range.mpr I.target
  par := I.parent
  dep := fun u => (I.route u).length
  root_depth := by rw [I.at_target]; rfl
  parent_mem := fun _ m ne => List.mem_range.mpr (I.step (List.mem_range.mp m) ne).2.1
  depth_step := by
    intro u m ne
    rw [(I.step (List.mem_range.mp m) ne).2.2,List.length_cons]

theorem InputTree.valid_iff : I.tree.valid u ↔ u<I.n := List.mem_range
#print axioms InputTree.valid_iff

theorem InputTree.edges (h : u<I.n) : v∈I.g u ↔ I.tree.edge u v := by
  constructor
  · intro m
    obtain ⟨hv,_,back⟩ := I.edge _ h _ m
    refine ⟨I.valid_iff.mpr h,I.valid_iff.mpr hv,?_⟩
    rcases Nat.le_total (I.route u).length (I.route v).length with le|le
    · obtain ⟨a,b⟩ := I.extend h m le
      exact .inr ⟨a,show I.parent v=u by simp [InputTree.parent,b]⟩
    obtain ⟨a,b⟩ := I.extend hv back le
    exact .inl ⟨a,show I.parent u=v by simp [InputTree.parent,b]⟩
  · rintro ⟨_,hv,⟨ne,rfl⟩|⟨ne,rfl⟩⟩
    · exact (I.step h ne).1
    have a := I.valid_iff.mp hv
    exact (I.edge _ a _ (I.step a ne).1).2.2
#print axioms InputTree.edges

theorem InputTree.route_size (h : u<I.n) : (I.route u).length<I.n := by
  obtain ⟨w,d⟩ := I.simple h
  have sub : u::I.route u ⊆ List.range I.n := by
    suffices ∀ {x l t}, Walk (fun a b => b∈I.g a) x l t → x<I.n →
        x::l ⊆ List.range I.n from this w h
    intro x l t p
    induction p with
    | nil => intro a; simpa using a
    | @cons x y l t m _ ih =>
      intro a z hz
      rcases List.mem_cons.mp hz with rfl|b
      · exact List.mem_range.mpr a
      exact ih (I.edge _ a _ m).1 b
  have q := (split_subset d List.nodup_range sub).length_eq
  rw [List.length_range,List.length_append,List.length_cons] at q
  omega
#print axioms InputTree.route_size
end Scan
end P2775Temporal
