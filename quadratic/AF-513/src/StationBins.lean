import ForkInventory
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

structure Bins where
  G : List Nat
  S : List Nat
  Y : List Nat

def otherPoints (T : RootedTree) (A : Holes) (y s h : Nat) :=
  nearest (T.cutTree.distance s)
    (T.vertices.filter fun x => A x && decide (1<h ∧ level T y x=h ∧ x≠s))

def forkBins (T : RootedTree) (A : Holes) (y s h m g : Nat) : Bins :=
  let u := ascent T y 1
  ⟨(groupChoice T A (siblings T u y) u g).holes,otherPoints T A y s h,yChoice T A u y m⟩

structure Indexed (f : Nat → Nat) (V : Nat → Prop) (xs : List Nat) : Prop where
  unique : xs.Nodup
  order : xs.Pairwise fun x z => f x ≤ f z
  mem : ∀ x, x∈xs ↔ V x

structure Inventory (T : RootedTree) (y s h : Nat) (H : Holes) (b : Bins) : Prop where
  peer : Indexed (T.cutTree.distance (ascent T y 1)) (fun x => H x=true ∧ SideAt T y 1 x) b.G
  other : Indexed (T.cutTree.distance s) (fun x => H x=true ∧ 1<h ∧ SideAt T y h x) b.S
  turn : Indexed (T.cutTree.distance (ascent T y 1)) (fun x => H x=true ∧ level T y x=0) b.Y

theorem ChosenGroups.turn_index (ch : ChosenGroups T A H u y m g) (ax : Axis T y u 1)
    (vh : ValidHoles T.cutTree H) :
    Indexed (T.cutTree.distance u) (fun x => H x=true ∧ level T y x=0) (yChoice T A u y m) := by
  obtain ⟨nd,_,sub⟩ := ch.y_list ax
  have shift : ∀ x∈yChoice T A u y m, T.cutTree.distance u x=T.cutTree.distance y x+1 :=
    fun _ hx => limb_true.mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp (sub hx)).2).2
  refine ⟨nd,?_,?_⟩
  · have ord : (yChoice T A u y m).Pairwise (fun x z => T.cutTree.distance y x≤T.cutTree.distance y z) :=
      List.pairwise_cons.mpr ⟨by simp [CutTree.distance,dist_diag],
        (choice_shape T A _ y ch.ci).2.2.2.1⟩
    exact ord.imp_of_mem fun mx mz le => by rw [shift _ mx,shift _ mz]; omega
  · intro x
    constructor
    · intro hx
      have f := (Bool.and_eq_true _ _).mp (List.mem_filter.mp (sub hx)).2
      exact ⟨f.1,ax.zero.mp f.2⟩
    · rintro ⟨free,zero⟩
      by_cases e : x=y
      · exact List.mem_cons.mpr (.inl e)
      exact List.mem_cons.mpr (.inr (ch.inner.mem_iff.mp (List.mem_filter.mpr
        ⟨vh _ free,by simp [interior,minusRegion,ax.zero.mpr zero,free,e]⟩)))

theorem CountEntry.bins (e : CountEntry T s A need d y h H n)
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (pos : 0<h) :
    ∃ m g, volume T H (limb T (ascent T y 1) y)=m ∧
      volume T H (siblings T (ascent T y 1) y)=g ∧
      Inventory T y s h H (forkBins T A y s h m g) := by
  obtain ⟨⟨m,g,ch⟩,other⟩ := e.inventory vs ns va ha pos
  obtain ⟨ax,vh,_⟩ := e.axis vs ns va ha
  have one := ax.first_axis pos
  obtain ⟨nd,_,_,ord,_⟩ := choice_shape T A _ (ascent T y 1) ch.cg
  refine ⟨m,g,ch.countY,ch.countG,⟨nd,ord,?_⟩,?_,ch.turn_index one vh⟩
  · intro x
    dsimp only [forkBins]
    rw [← ch.peer.mem_iff,points,List.mem_filter,Bool.and_eq_true]
    exact ⟨fun f => ⟨f.2.1,one.side f.2.2⟩,fun f =>
      ⟨vh _ f.1,f.1,one.sibling.mpr ⟨f.2.level_eq ax.vy,f.2.off⟩⟩⟩
  · refine ⟨(nearest_perm _ _).nodup_iff.mpr (List.filter_sublist.nodup T.nd),nearest_order _ _,?_⟩
    intro x
    dsimp only [forkBins,otherPoints]
    rw [(nearest_perm _ _).mem_iff,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨_,free,lt,lev,ne⟩
      have side := side_at_level ax.vy pos ax.strict lev (by rwa [ax.top])
      exact ⟨(other x lt side).trans free,lt,side⟩
    · rintro ⟨free,lt,side⟩
      exact ⟨vh _ free,(other x lt side).symm.trans free,lt,side.level_eq ax.vy,by
        rw [← ax.top]; exact side.off⟩

#print axioms ChosenGroups.turn_index
#print axioms CountEntry.bins

end P2775Temporal
