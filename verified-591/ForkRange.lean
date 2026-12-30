import OfferCalls
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

inductive Seed where
  | child (y : Nat)
  | probe (y : Nat)
  | deep (l : List Nat) (u y : Nat)

inductive Eligible (T : RootedTree) (s : Nat) : Seed → Prop where
  | child {y} : T.valid y → ForkAt T s y → Child T.par T.root s y → Eligible T s (.child y)
  | probe {y} : T.valid y → T.par s≠T.root → (∀ b, ForkAt T s b) →
      Child T.par T.root s y → Eligible T s (.probe y)
  | deep {l u y a r} : Deep T s l u → ForkAt T u y → Child T.par T.root u y →
      P2775Trace.Walk T.cutTree.edge s (l++[u,y]) y → l++[u,y]=a::r → Eligible T s (.deep l u y)

def mLoop (T : RootedTree) (A : Holes) (u y blocked : Nat) (fixed : Bool)
    (make : Nat → Nat → ForkInput) :=
  let Y := volume T A (limb T u y)
  let G := volume T A (siblings T u y)
  (List.range' 1 (T.vertices.countP (limb T u y))).flatMap fun (m : Nat) =>
    let g := (Y:Int)+G-blocked-m
    if 0≤g ∧ g≤(T.vertices.countP (siblings T u y):Int) ∧ (fixed=true → m=Y)
      then [make m g.toNat] else []

theorem m_loop (T : RootedTree) (A : Holes) (u y d : Nat) (fixed : Bool)
    (make : Nat → Nat → ForkInput) (f : ForkInput) :
    f∈mLoop T A u y d fixed make ↔
    ∃ m g, 1≤m ∧ m≤T.vertices.countP (limb T u y) ∧ g≤T.vertices.countP (siblings T u y) ∧
      m+g+d=volume T A (limb T u y)+volume T A (siblings T u y) ∧
      (fixed=true → m=volume T A (limb T u y)) ∧ f=make m g := by
  simp only [mLoop,List.mem_flatMap,List.mem_range'_1]
  constructor
  · rintro ⟨m,hm,h⟩
    split at h
    · rename_i guard
      obtain rfl := List.mem_singleton.mp h
      exact ⟨m,_,hm.1,by omega,by omega,by omega,guard.2.2,rfl⟩
    · simp at h
  · rintro ⟨m,g,hm,hi,hg,eq,ok,rfl⟩
    refine ⟨m,⟨hm,by omega⟩,?_⟩
    rw [if_pos ⟨by omega,by omega,ok⟩,List.mem_singleton]
    congr 1
    omega
#print axioms m_loop
end Scan
end P2775Temporal
