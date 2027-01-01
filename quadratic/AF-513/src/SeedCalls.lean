import ForkRange
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

def expandSeed (T : RootedTree) (s : Nat) (A : Holes) : Seed → List ForkInput
  | .child y => mLoop T A s y 0 true fun m g => ⟨false,y,1,m,g,forkPrice T A s y m g+2⟩
  | .probe y => mLoop T A s y 0 false fun m g => ⟨!(A (T.par s)),y,1,m,g,forkPrice T A s y m g+4⟩
  | .deep l u y => mLoop T A u y (blockedCount T A (chainRegion l u)) false fun m g =>
      ⟨false,y,l.length+2,m,g,chainPrice T A s l u+forkPrice T A u y m g+2*(l.length+2)⟩

theorem seed_calls {seeds : List Seed} (A : Holes)
    (cover : ∀ z, z∈seeds ↔ Eligible T s z) :
    ForkList T s A (seeds.flatMap (expandSeed T s A)) := by
  rintro ⟨need,y,h,m,g,base⟩
  rw [List.mem_flatMap]
  simp only
  constructor
  · rintro ⟨z,mz,mf⟩
    cases (cover z).mp mz with
    | @child x vx fork cy =>
      rw [expandSeed,m_loop] at mf
      obtain ⟨m,g,lo,_,_,eq,fix,e⟩ := mf
      obtain rfl := fix rfl
      have eg : g=volume T A (siblings T s x) := by omega
      subst g
      simp [forkPrice,net] at e
      rcases e with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      exact .child vx fork cy lo
    | probe vx np fork cy =>
      rw [expandSeed,m_loop] at mf
      obtain ⟨m,g,lo,hi,hg,eq,_,e⟩ := mf
      cases e
      exact .probe vx np fork cy lo hi hg eq
    | deep d fork cy walk head =>
      rw [expandSeed,m_loop] at mf
      obtain ⟨m,g,lo,hi,hg,eq,_,e⟩ := mf
      cases e
      exact .deep d fork cy walk head lo hi hg eq
  · intro f
    cases f with
    | @child x vx fork cy lo =>
      refine ⟨.child y,(cover _).mpr (.child vx fork cy),?_⟩
      rw [expandSeed,m_loop]
      exact ⟨_,volume T A (siblings T s y),lo,volume_cap _ _ _,volume_cap _ _ _,rfl,fun _ => rfl,by simp [forkPrice,net]⟩
    | @probe x m g vx np fork cy lo hi hg eq =>
      refine ⟨.probe y,(cover _).mpr (.probe vx np fork cy),?_⟩
      rw [expandSeed,m_loop]
      exact ⟨m,g,lo,hi,hg,eq,by simp,rfl⟩
    | @deep l u x a r m g d fork cy walk head lo hi hg eq =>
      refine ⟨.deep l u y,(cover _).mpr (.deep d fork cy walk head),?_⟩
      rw [expandSeed,m_loop]
      exact ⟨m,g,lo,hi,hg,eq,by simp,rfl⟩
#print axioms seed_calls
end Scan
end P2775Temporal
