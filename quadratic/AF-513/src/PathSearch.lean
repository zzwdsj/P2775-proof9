import RootInput
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Trace

-- A failed child restores the caller's line. A hit retains the extended line.
inductive Search where
  | exhausted
  | miss
  | hit (line : List Nat)

def visit (f : Nat → Search) : List Nat → Search
  | [] => .miss
  | v::vs => match f v with
    | .miss => visit f vs
    | r => r

def cppPath (g : Nat → List Nat) (t : Nat) : Nat → Nat → Nat → List Nat → Search
  | 0,_,_,_ => .exhausted
  | k+1,u,p,line =>
    let stack := line++[u]
    if u=t then .hit stack
    else visit (fun v => cppPath g t k v u stack) ((g u).filter (· != p))

theorem visit_miss {l : List Nat} {f : Nat → Search}
    (h : ∀ v∈l, f v=.miss) : visit f l=.miss := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [visit,h x (.head _)]
    exact ih (fun _ m => h _ (.tail _ m))
#print axioms visit_miss

theorem visit_hit {l line : List Nat} {f : Nat → Search} {x : Nat}
    (m : x∈l) (yes : f x=.hit line)
    (no : ∀ v∈l, v≠x → f v=.miss) : visit f l=.hit line := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    by_cases e : y=x
    · rw [visit,e,yes]
    rw [visit,no y (.head _) e]
    exact ih ((List.mem_cons.mp m).resolve_left (Ne.symm e)) (fun _ b => no _ (.tail _ b))
#print axioms visit_hit

variable (I : InputTree) {u v p k : Nat}

theorem InputTree.down (h : u<I.n) (a : v∈I.g u) (b : v≠I.parent u) :
    v<I.n ∧ v≠I.t ∧ I.parent v=u := by
  have e := (I.edges h).mp a
  exact ⟨I.valid_iff.mp e.2.1,e.2.2.resolve_left (fun z => b z.2.symm)⟩
#print axioms InputTree.down

theorem InputTree.dead_end (h : u<I.n) (ne : u≠I.t)
    (room : I.n≤(I.route u).length+k) (line : List Nat) :
    cppPath I.g I.t k u (I.parent u) line=.miss := by
  induction k generalizing u line with
  | zero => have := I.route_size h; omega
  | succ k ih =>
    rw [cppPath,if_neg ne]
    apply visit_miss
    intro v m
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    obtain ⟨hv,nv,e⟩ := I.down h a (bne_iff_ne.mp b)
    have d := congrArg List.length (I.step hv nv).2.2
    rw [e,List.length_cons] at d
    have r := ih hv nv (by omega) (line++[u])
    rw [e] at r
    exact r
#print axioms InputTree.dead_end
end Scan
end P2775Temporal
