import PriceArrays
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

-- Last index includes the walk down and back, and the two probe steps when present.
inductive ArithmeticFork (T : RootedTree) (s : Nat) (A : Holes) :
    Bool → Nat → Nat → Nat → Nat → Nat → Prop where
  | child {y} : T.valid y → ForkAt T s y → Child T.par T.root s y →
      1≤volume T A (limb T s y) →
      ArithmeticFork T s A false y 1 (volume T A (limb T s y)) (volume T A (siblings T s y))
        (adjustPrice T A s y (volume T A (limb T s y)) (volume T A (siblings T s y))+2)
  | probe {y m g} : T.valid y → T.par s≠T.root → (∀ b, ForkAt T s b) →
      Child T.par T.root s y → 1≤m → m≤T.vertices.countP (limb T s y) →
      g≤T.vertices.countP (siblings T s y) →
      m+g=volume T A (limb T s y)+volume T A (siblings T s y) →
      ArithmeticFork T s A (!(A (T.par s))) y 1 m g (forkPrice T A s y m g+4)
  | deep {l u y a r m g} : Deep T s l u → ForkAt T u y → Child T.par T.root u y →
      Walk T.cutTree.edge s (l++[u,y]) y → l++[u,y]=a::r →
      1≤m → m≤T.vertices.countP (limb T u y) → g≤T.vertices.countP (siblings T u y) →
      m+g+blockedCount T A (chainRegion l u)=volume T A (limb T u y)+volume T A (siblings T u y) →
      ArithmeticFork T s A false y (l.length+2) m g
        (chainPrice T A s l u+forkPrice T A u y m g+2*(l.length+2))

theorem CountEntry.fork (e : CountEntry T s A need d y h H n) (vs : T.valid s)
    (ns : s≠T.root) (pos : 0<h) :
    ∃ m g, ArithmeticFork T s A need y h m g (n+d.length+h) ∧
      ChosenGroups T A H (ascent T y 1) y m g := by
  cases e with
  | direct => omega
  | child vy f cy l =>
    rw [show ascent T _ 1=s from cy.2]
    exact ⟨_,_,.child vy f cy l,(shallow_layout vs ns vy cy).chosen A l (volume_cap _ _ _) (volume_cap _ _ _)⟩
  | probe vy np f cy l cm cg eq =>
    rw [show ascent T _ 1=s from cy.2]
    exact ⟨_,_,.probe vy np f cy l cm cg eq,(shallow_layout vs ns vy cy).chosen A l cm cg⟩
  | @deep l u y a r m g deep f cy walk head pm cm cg eq =>
    rw [show ascent T _ 1=u from cy.2]
    refine ⟨m,g,?_,(deep.layout (Walk.valid_vertices walk vs) head cy).chosen A pm cm cg⟩
    rw [List.length_append,show [u,y].length=2 from rfl, Nat.add_assoc _ (l.length+2),
      ← Nat.two_mul]
    exact .deep deep f cy walk head pm cm cg eq

theorem ArithmeticFork.entry (e : ArithmeticFork T s A need y h m g n)
    (vs : T.valid s) (ns : s≠T.root) :
    ∃ d H p, CountEntry T s A need d y h H p ∧
      0<h ∧ n=p+d.length+h ∧ ChosenGroups T A H (ascent T y 1) y m g := by
  cases e with
  | child vy f cy l =>
    rw [show ascent T _ 1=s from cy.2]
    exact ⟨_,_,_,.child vy f cy l,by decide,rfl,
      (shallow_layout vs ns vy cy).chosen A l (volume_cap _ _ _) (volume_cap _ _ _)⟩
  | probe vy np f cy l cm cg eq =>
    rw [show ascent T _ 1=s from cy.2]
    exact ⟨_,_,_,.probe vy np f cy l cm cg eq,by decide,rfl,
      (shallow_layout vs ns vy cy).chosen A l cm cg⟩
  | @deep l u y a r m g deep f cy walk head pm cm cg eq =>
    rw [show ascent T _ 1=u from cy.2]
    exact ⟨_,_,_,.deep deep f cy walk head pm cm cg eq,by omega,
      by simp only [List.length_append,List.length_cons,List.length_nil]; omega,
      (deep.layout (Walk.valid_vertices walk vs) head cy).chosen A pm cm cg⟩

theorem CountEntry.indexed (e : CountEntry T s A need d y h H n)
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (pos : 0<h) (ch : ChosenGroups T A H (ascent T y 1) y m g) :
    Inventory T y s h H (forkBins T A y s h m g) := by
  obtain ⟨m',g',em,eg,inv⟩ := e.bins vs ns va ha pos
  rw [← ch.countY,← ch.countG,em,eg]
  exact inv

#print axioms CountEntry.fork
#print axioms ArithmeticFork.entry
#print axioms CountEntry.indexed

end P2775Temporal
