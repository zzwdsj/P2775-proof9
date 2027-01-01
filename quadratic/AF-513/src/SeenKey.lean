import TwinPay
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

inductive Invocation where
  | child
  | probe
  | deep (l : List Nat) (u : Nat)
  deriving DecidableEq

def invocation : Seed → Invocation
  | .child _ => .child
  | .probe _ => .probe
  | .deep l u _ => .deep l u

def tip : Seed → Nat
  | .child y | .probe y | .deep _ _ y => y

def Invocation.center (s : Nat) : Invocation → Nat
  | .child | .probe => s
  | .deep _ u => u

def Adj.seenKey (G : Adj T) (A : Holes) (z : Seed) :=
  (invocation z,G.signature A (tip z))

theorem seed_site (G : Adj T) (vs : T.valid s) (ns : s≠T.root) {z : Seed}
    (m : z∈G.seeds s) :
    let u := (invocation z).center s
    T.valid u ∧ u≠T.root ∧ tip z∈G.kids u := by
  cases (G.cover vs ns z).mp m with
  | child vy _ cy | probe vy _ _ cy => exact ⟨vs,ns,(G.kid vs ns).mpr ⟨vy,cy⟩⟩
  | @deep l u y a r d f cy w e =>
    have valid := P2775Tree.Walk.valid_vertices w vs
    have vu := valid u (by simp)
    have nu := deep_nonroot d
    exact ⟨vu,nu,(G.kid vu nu).mpr ⟨valid y (by simp),cy⟩⟩
#print axioms seed_site

theorem expand_twins {G : Adj T} {z q : Seed} {f : ForkInput}
    (same : invocation z=invocation q)
    (w : Twins G A ((invocation z).center s) (tip z) (tip q))
    (m : f∈expandSeed T s A z) :
    f.y=tip z ∧ reTip (tip q) f∈expandSeed T s A q := by
  constructor
  · cases z <;> rw [expandSeed,m_loop] at m <;>
      obtain ⟨_,_,_,_,_,_,_,rfl⟩ := m <;> rfl
  cases z <;> cases q <;> simp only [invocation,Invocation.deep.injEq] at same <;> try contradiction
  · exact w.loop 0 true (fun y m g p => ⟨false,y,1,m,g,p+2⟩) (by intros; rfl) m
  · exact w.loop 0 false (fun y m g p => ⟨!(A (T.par s)),y,1,m,g,p+4⟩) (by intros; rfl) m
  · rename_i l u y l' u' v
    obtain ⟨rfl,rfl⟩ := same
    exact w.loop (blockedCount T A (chainRegion l u)) false
      (fun y m g p => ⟨false,y,l.length+2,m,g,chainPrice T A s l u+p+2*(l.length+2)⟩)
      (by intros; rfl) m
#print axioms expand_twins
end Scan
end P2775Temporal
