import RootedEncoding
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Trace

-- Input hypotheses use only the unrooted adjacency lists and the target.
structure InputTree where
  n : Nat
  t : Nat
  g : Nat → List Nat
  target : t<n
  nd : ∀ u, u<n → (g u).Nodup
  edge : ∀ u, u<n → ∀ v∈g u, v<n ∧ u≠v ∧ u∈g v
  connected : ∀ u, u<n → ∃ l, Walk (fun x y => y∈g x) u l t
  unique : ∀ u, u<n → ∀ l k, Walk (fun x y => y∈g x) u l t → (u::l).Nodup →
    Walk (fun x y => y∈g x) u k t → (u::k).Nodup → l=k

variable (I : InputTree) {u v : Nat} {l : List Nat}

def InputTree.Simple (u : Nat) (l : List Nat) :=
  Walk (fun x y => y∈I.g x) u l I.t ∧ (u::l).Nodup

theorem InputTree.hasPath (u : Nat) : ∃ l, u<I.n → I.Simple u l := by
  by_cases h : u<I.n
  · obtain ⟨_,w⟩ := I.connected u h
    obtain ⟨l,p,q⟩ := Walk.erase_loops w
    exact ⟨l,fun _ => ⟨p,q⟩⟩
  exact ⟨[],fun d => False.elim (h d)⟩
#print axioms InputTree.hasPath

noncomputable def InputTree.route (u : Nat) := Classical.choose (I.hasPath u)

theorem InputTree.simple (h : u<I.n) : I.Simple u (I.route u) :=
  Classical.choose_spec (I.hasPath u) h
#print axioms InputTree.simple

theorem InputTree.route_eq (h : u<I.n) (p : I.Simple u l) : I.route u=l :=
  I.unique u h _ _ (I.simple h).1 (I.simple h).2 p.1 p.2
#print axioms InputTree.route_eq

theorem InputTree.at_target : I.route I.t=[] :=
  I.route_eq I.target ⟨.nil _,by simp⟩
#print axioms InputTree.at_target

theorem InputTree.tail (h : u<I.n) (e : I.route u=v::l) :
    v∈I.g u ∧ v<I.n ∧ I.route v=l := by
  obtain ⟨w,d⟩ := I.simple h
  rw [e] at w d
  cases w with
  | cons a b =>
    have hv := (I.edge u h v a).1
    exact ⟨a,hv,I.route_eq hv ⟨b,(List.nodup_cons.mp d).2⟩⟩
#print axioms InputTree.tail

theorem InputTree.shorter (h : u<I.n) (m : v∈I.route u) :
    (I.route v).length < (I.route u).length := by
  generalize e : I.route u=l at m ⊢
  induction l generalizing u with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨_,hx,b⟩ := I.tail h e
    rcases List.mem_cons.mp m with rfl|m
    · simp [b]
    exact Nat.lt_succ_of_lt (ih hx b m)
#print axioms InputTree.shorter

theorem InputTree.extend (h : u<I.n) (a : v∈I.g u)
    (le : (I.route u).length≤(I.route v).length) :
    v≠I.t ∧ I.route v=u::I.route u := by
  obtain ⟨hv,ne,back⟩ := I.edge _ h _ a
  have no : v∉I.route u := fun m => Nat.not_lt.mpr le (I.shorter h m)
  have e : I.route v=u::I.route u :=
    I.route_eq hv ⟨.cons back (I.simple h).1,List.nodup_cons.mpr
      ⟨by simp [Ne.symm ne,no],(I.simple h).2⟩⟩
  refine ⟨?_,e⟩
  rintro rfl
  rw [I.at_target] at e
  contradiction
#print axioms InputTree.extend
end Scan
end P2775Temporal
