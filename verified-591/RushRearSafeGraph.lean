import FinalIntegrationVerifiedOwners
namespace P2775Temporal.Scan.FinalIntegration.RushRearSafe
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def Covers {α : Type} (P : α → Prop) (l : List α) := ∀ e ∈ l, P e

theorem cat {α : Type} {P : α → Prop} {x y : List α} :
    Covers P (x++y) ↔ Covers P x ∧ Covers P y := by
  simp [Covers, or_imp, forall_and]

theorem many {α β : Type} {P : β → Prop} {l : List α} {f : α → List β}
    (h : ∀ x ∈ l, Covers P (f x)) : Covers P (l.flatMap f) := by
  intro e m
  obtain ⟨x,mx,me⟩ := List.mem_flatMap.mp m
  exact h x mx e me

theorem cons {α : Type} {P : α → Prop} {x : α} {l : List α} :
    Covers P (x::l) ↔ P x ∧ Covers P l := by
  simp [Covers]

theorem nil {α : Type} {P : α → Prop} : Covers P [] := by simp [Covers]

def parent (n p : Nat) : Int := if p=n then -1 else p

def Vertex (I : InputTree) (u p : Nat) :=
  Index u I.n ∧ Machine (parent I.n p) ∧ (I.g u).length ≤ I.n ∧
  ∀ v∈I.g u, Index v I.n ∧ (v≠p ↔ (v:Int)≠parent I.n p)

theorem vertex (b : Board I W) {u p : Nat} (hu : u<I.n) (hp : p≤I.n) : Vertex I u p := by
  obtain ⟨ix,_,sz,_,vs,_⟩ := graph_access I b.small u hu false
  have := b.small
  refine ⟨ix,by unfold Machine parent; split <;> omega,sz,?_⟩
  intro v m
  have := (I.edge u hu v m).1
  exact ⟨vs v m,by unfold parent; split <;> omega⟩

inductive TreeOp (I : InputTree) (A : Holes) : Op → Prop where
  | test (s t) : TreeOp I A (.test s t)
  | enter {u p : Nat} : Vertex I u p → TreeOp I A (.calc "path" [u,p])
  | push {k : Nat} : k<2*I.n → TreeOp I A (.vector "line" (.push k))
  | pop {k : Nat} : k<2*I.n → TreeOp I A (.vector "line" (.resize k))
  | read {u : Nat} (s) : Index u I.n → Index (A u).toNat 2 →
      TreeOp I A (.read s u (A u).toNat)
  | depth {u p d : Nat} : Vertex I u p → p<I.n → Index (A u).toNat 2 →
      d≤I.n → Machine ((d:Int)+1) → TreeOp I A (.calc "collect.push" [u,p,d,(A u).toNat])
  | dist {k : Nat} : k<I.n → TreeOp I A (.calc "D" [((k+1:Nat):Int)-1])

theorem visit {p : Nat} {f : Nat → TraceFinal.Run Search} {l : List Nat}
    (h : ∀ v∈l, v≠p → Covers (TreeOp I W.holes) (f v).1) :
    Covers (TreeOp I W.holes) (visitNext p f l).1 := by
  induction l with
  | nil => exact cons.mpr ⟨.test ..,nil⟩
  | cons v vs ih =>
    have t := ih (fun x m => h x (.tail _ m))
    rw [visitNext]
    simp only [pre, List.cons_append,List.nil_append]
    refine cons.mpr ⟨.test ..,?_⟩
    split
    · exact t
    · rename_i ne
      have q := h v (.head _) ne
      cases e : (f v).2 <;> first | exact q | exact cat.mpr ⟨q,t⟩

theorem path_ops (b : Board I W) {k u p : Nat} {stk : List Nat}
    (hu : u<I.n) (hp : p≤I.n) (cap : stk.length+k≤2*I.n) :
    Covers (TreeOp I W.holes) (path I.g I.t k u p stk).1 := by
  induction k generalizing u p stk with
  | zero => exact nil
  | succ k ih =>
    have head : Covers (TreeOp I W.holes)
        [.calc "path" [u,p],.vector "line" (.push stk.length),.test "u==t" (decide (u=I.t))] :=
      cons.mpr ⟨.enter (vertex b hu hp),cons.mpr ⟨.push (by omega),cons.mpr ⟨.test ..,nil⟩⟩⟩
    rw [path]
    split
    · exact head
    · refine cat.mpr ⟨cat.mpr ⟨head,visit ?_⟩,?_⟩
      · intro v m _
        exact ih (I.edge _ hu _ m).1 (by omega) (by simp; omega)
      · split
        · exact cons.mpr ⟨.pop (by omega),nil⟩
        · exact nil

theorem collect_ops (b : Board I W) {k u p d : Nat} (hu : u<I.n) (hp : p<I.n)
    (cap : d+k≤I.n+1) :
    Covers (TreeOp I W.holes) (TraceFinal.collect I.g W.holes k u p d) := by
  induction k generalizing u p d with
  | zero => exact nil
  | succ k ih =>
    have hi := b.small
    rw [TraceFinal.collect]
    refine cat.mpr ⟨cat.mpr ⟨cons.mpr ⟨.depth (vertex b hu (by omega)) hp
      ((safety b).1 u hu).2.1 (by omega) (by unfold Machine; omega),nil⟩,many ?_⟩,
      cons.mpr ⟨.test ..,nil⟩⟩
    intro v m
    refine cat.mpr ⟨cons.mpr ⟨.test ..,nil⟩,?_⟩
    split
    · exact nil
    · exact ih (I.edge _ hu _ m).1 hu (by omega)

theorem first_ops (b : Board I W) : Covers (TreeOp I W.holes) (firstLog I W) := by
  obtain ⟨s,bit,_⟩ := (safety b).1 _ b.start
  refine cat.mpr ⟨cons.mpr ⟨.read _ s bit,nil⟩,cat.mpr ⟨?_,?_⟩⟩
  · unfold search
    split
    · rw [(dfs_eq ..).1]
      exact path_ops b b.start (by omega) (by simp; omega)
    · exact nil
  · split
    · refine cons.mpr ⟨.dist (I.route_size b.start),?_⟩
      rw [(all_eq ..).1]
      rw [cat]
      constructor
      · intro e m
        obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
        have ix := (read_bound b v mv).1
        exact .read _ ix ((safety b).1 v (by unfold Index at ix; omega)).2.1
      · split
        · exact cons.mpr ⟨.test ..,nil⟩
        · exact nil
    · exact nil

#print axioms cat
#print axioms many
#print axioms cons
#print axioms nil
#print axioms vertex
#print axioms visit
#print axioms path_ops
#print axioms collect_ops
#print axioms first_ops
end P2775Temporal.Scan.FinalIntegration.RushRearSafe
