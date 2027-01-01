import BoardTransport
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

variable {m g : Nat} {C V : Region}

def shallowHoles (T : RootedTree) (A : Holes) (s y m g : Nat) :=
  joint T A (back T s (T.par s)) (· == s) s y m g

def forkPrice (T : RootedTree) (A : Holes) (u y m g : Nat) :=
  net (volume T A (limb T u y)) m + adjustPrice T A u y m g

-- Indices are need, actual descent walk, turn, layer of s, computed holes and fee.
inductive CountEntry (T : RootedTree) (s : Nat) (A : Holes) :
    Bool → List Nat → Nat → Nat → Holes → Nat → Prop where
  | direct : CountEntry T s A false [] s 0 A 0
  | child {y} : T.valid y → ForkAt T s y → Child T.par T.root s y →
      1≤volume T A (limb T s y) →
      CountEntry T s A false [y] y 1
        (shallowHoles T A s y (volume T A (limb T s y)) (volume T A (siblings T s y)))
        (adjustPrice T A s y (volume T A (limb T s y)) (volume T A (siblings T s y)))
  | probe {y m g} : T.valid y → T.par s≠T.root → (∀ b, ForkAt T s b) →
      Child T.par T.root s y → 1≤m → m≤T.vertices.countP (limb T s y) →
      g≤T.vertices.countP (siblings T s y) →
      m+g=volume T A (limb T s y)+volume T A (siblings T s y) →
      CountEntry T s A (!(A (T.par s))) [T.par s,s,y] y 1
        (shallowHoles T A s y m g) (forkPrice T A s y m g)
  | deep {l u y a r m g} : Deep T s l u → ForkAt T u y → Child T.par T.root u y →
      Walk T.cutTree.edge s (l++[u,y]) y → l++[u,y]=a::r →
      1≤m → m≤T.vertices.countP (limb T u y) → g≤T.vertices.countP (siblings T u y) →
      m+g+blockedCount T A (chainRegion l u)=volume T A (limb T u y)+volume T A (siblings T u y) →
      CountEntry T s A false (l++[u,y]) y (l.length+2)
        (joint T A (limb T s a) (chainRegion l u) u y m g)
        (chainPrice T A s l u+forkPrice T A u y m g)

theorem Layout.identify (layout : Layout T V C u y) (va : ValidHoles T.cutTree A)
    (vh : ValidHoles T.cutTree H) (ch : ChosenGroups T A H u y m g)
    (clear : ∀ z, C z=true → H z=true)
    (out : ∀ z, back T s (T.par s) z=true → V z=false → A z=H z) :
    ∀ z, back T s (T.par s) z=true → joint T A V C u y m g z=H z := by
  intro z bz
  by_cases vz : T.valid z
  · cases mem : V z
    · simp [joint,mem,out z bz mem]
    by_cases c : C z=true
    · simp [joint,mem,c,clear z c]
    by_cases eq : z=y
    · subst z
      simp [joint,mem,ch.tip]
    have v : z∈T.vertices := vz
    cases limbZ : limb T u y z
    · have gg : siblings T u y z=true := by
        rw [← layout.rest z vz]; simp [minusRegion,mem,c,limbZ]
      apply Bool.eq_iff_iff.mpr
      simpa [joint,mem,c,eq,limbZ,points,v,gg] using (ch.peer.mem_iff (a:=z)).symm
    · have ii : interior T u y z=true := by simp [interior,minusRegion,limbZ,eq]
      apply Bool.eq_iff_iff.mpr
      simpa [joint,mem,c,eq,limbZ,points,v,ii] using (ch.inner.mem_iff (a:=z)).symm
  · exact Classical.byContradiction (fun ne =>
      vz (changed_valid (layout.joint_valid va ch.cm ch.cg) vh ne))

theorem RearBoard.limb_balance {d : List Nat} (b : RearBoard T s A d y B)
    {l : List Nat} (eq : d=a::l) : BalancedOn T A B (limb T s a) := by
  obtain ⟨v,r,e,_,bal⟩ := b.chosen
  rw [eq] at e
  cases e
  exact bal

theorem Layout.snap {l : List Nat} (layout : Layout T V C u y)
    (va : ValidHoles T.cutTree A) (vb : ValidHoles T.cutTree B)
    (bal : BalancedOn T A B V) (ax : Axis T y u 1) (tip : B y=true)
    (toll : TollWitness T A B u y l) (pk : Good T y P)
    (route : ExactRoute T.cutTree (ascent T y) (T.dep y) P B n) :
    let m := volume T B (limb T u y)
    let g := volume T B (siblings T u y)
    let H := joint T A V C u y m g
    ∃ Q N, Good T y Q ∧ layers Q=layers P ∧ Routing T y Q H N ∧
      adjustPrice T A u y m g + travel T N ≤ innerBill T A B l + n := by
  have pos : 1≤volume T B (limb T u y) := List.countP_pos_iff.mpr
    ⟨y,layout.tip.1,(Bool.and_eq_true _ _).mpr ⟨tip,layout.tip.2⟩⟩
  have ch := layout.chosen A pos (volume_cap _ _ _) (volume_cap T B (siblings T u y))
  apply toll.transport va vb (layout.joint_valid va ch.cm ch.cg) ax tip ch _ pk route
  intro x free out off
  cases m : V x
  · simp [joint,m,bal.outside _ m,free]
  have center : C x=true := by
    apply Classical.byContradiction
    intro no
    apply off
    rw [← layout.rest x (vb _ free)]
    simp [minusRegion,m,Bool.eq_false_iff.mpr no,out]
  simp [joint,m,center]

#print axioms Layout.identify
#print axioms RearBoard.limb_balance
#print axioms Layout.snap

end P2775Temporal
