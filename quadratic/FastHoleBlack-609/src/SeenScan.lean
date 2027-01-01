import SeenKey
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

def firstOnly {α β : Type} [DecidableEq β] (key : α → β) : List β → List α → List α
  | _,[] => []
  | seen,x::l => if key x∈seen then firstOnly key seen l
      else x::firstOnly key (key x::seen) l

theorem first_only {α β : Type} [DecidableEq β] (key : α → β) (seen : List β) (l : List α) :
    firstOnly key seen l ⊆ l ∧ ∀ x∈l, key x∈seen ∨ ∃ y∈firstOnly key seen l, key x=key y := by
  induction l generalizing seen with
  | nil => simp [firstOnly]
  | cons x l ih =>
    rw [firstOnly]
    split
    · rename_i old
      obtain ⟨sub,rep⟩ := ih seen
      refine ⟨fun _ m => .tail _ (sub m),?_⟩
      intro y m
      rcases List.mem_cons.mp m with rfl|a
      · exact .inl old
      exact rep y a
    · obtain ⟨sub,rep⟩ := ih (key x::seen)
      refine ⟨List.cons_subset_cons _ sub,?_⟩
      intro y m
      rcases List.mem_cons.mp m with rfl|a
      · exact .inr ⟨_,.head _,rfl⟩
      rcases rep y a with h|⟨z,h,e⟩
      · rcases List.mem_cons.mp h with e|b
        · exact .inr ⟨_,.head _,e⟩
        exact .inl b
      exact .inr ⟨_,.tail _ h,e⟩
#print axioms first_only

def seedOutput (T : RootedTree) (s : Nat) (A : Holes) (z : Seed) :=
  (expandSeed T s A z).flatMap (payCalls T s A)

theorem Adj.seen_transfer (G : Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) {z q : Seed}
    (mz : z∈G.seeds s) (mq : q∈G.seeds s) (eq : G.seenKey A z=G.seenKey A q) :
    seedOutput T s A z ⊆ seedOutput T s A q := by
  obtain ⟨same,sig⟩ := Prod.mk.inj eq
  obtain ⟨vu,nu,my⟩ := seed_site G vs ns mz
  have mv := (seed_site G vs ns mq).2.2
  rw [← same] at mv
  have w : Twins G A ((invocation z).center s) (tip z) (tip q) :=
    ⟨vu,nu,my,mv,G.vector_eq vu nu my mv sig⟩
  have all := seed_calls A (G.cover vs ns)
  rintro ⟨t,c⟩ m
  obtain ⟨⟨b,y,h,j,g,p⟩,mf,call⟩ := List.mem_flatMap.mp m
  obtain ⟨e,mv'⟩ := expand_twins same w mf
  change y=tip z at e
  subst y
  have a := (all _).mp (List.mem_flatMap.mpr ⟨z,mz,mf⟩)
  have b' := (all _).mp (List.mem_flatMap.mpr ⟨q,mq,mv'⟩)
  refine List.mem_flatMap.mpr ⟨_,mv',?_⟩
  exact Eq.mp (congrFun (congrFun (w.pay vs ns va ha a b') t) c)
    (show pricesOf (payCalls T s A ⟨b,tip z,h,j,g,p⟩) t c from call)
#print axioms Adj.seen_transfer
end Scan
end P2775Temporal
