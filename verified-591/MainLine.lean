import PathSearch
import CanonicalRoute
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Trace

variable (I : InputTree) {u p k i : Nat}

theorem InputTree.hit (h : u<I.n) (prev : u≠I.t → I.parent u≠p)
    (room : I.n+(I.route u).length≤k) (line : List Nat) :
    cppPath I.g I.t k u p line=.hit (line++(u::I.route u)) := by
  induction k generalizing u p line with
  | zero => omega
  | succ k ih =>
    by_cases ne : u=I.t
    · subst u; rw [cppPath,if_pos rfl,I.at_target]
    rw [cppPath,if_neg ne]
    obtain ⟨a,hp,e⟩ := I.step h ne
    have d := congrArg List.length e
    rw [List.length_cons] at d
    refine visit_hit (x:=I.parent u) ?_ ?_ ?_
    · exact List.mem_filter.mpr ⟨a,by simpa using prev ne⟩
    · have no : I.parent u≠I.t → I.parent (I.parent u)≠u := by
        intro z w
        have q := congrArg List.length (I.step hp z).2.2
        rw [w,List.length_cons] at q
        omega
      rw [ih hp no (by omega),List.append_assoc,e]
      rfl
    intro v m b
    obtain ⟨hv,nv,w⟩ := I.down h (List.mem_filter.mp m).1 b
    have r := I.dead_end (k:=k) hv nv (by omega) (line++[u])
    rw [w] at r
    exact r
#print axioms InputTree.hit

def pathFrom (g : Nat → List Nat) (n t s : Nat) :=
  cppPath g t (n+n) s n []

theorem InputTree.path_spec (h : u<I.n) :
    pathFrom I.g I.n I.t u=.hit (u::I.route u) :=
  I.hit h (fun ne => Nat.ne_of_lt (I.step h ne).2.1)
    (Nat.add_le_add_left (Nat.le_of_lt (I.route_size h)) _) []
#print axioms InputTree.path_spec

theorem ascent_succ_start (T : RootedTree) (u i : Nat) :
    ascent T u (i+1)=ascent T (T.par u) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg T.par ih
#print axioms ascent_succ_start

theorem InputTree.line_at (h : u<I.n) (cap : i≤I.tree.dep u) :
    (u::I.route u)[i]?=some (ascent I.tree u i) := by
  change i≤(I.route u).length at cap
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    have ne : u≠I.t := by
      rintro rfl
      rw [I.at_target] at cap
      contradiction
    obtain ⟨_,hp,e⟩ := I.step h ne
    rw [e,List.length_cons] at cap
    rw [e,List.getElem?_cons_succ,ascent_succ_start]
    exact ih hp (by omega)
#print axioms InputTree.line_at
end Scan
end P2775Temporal
