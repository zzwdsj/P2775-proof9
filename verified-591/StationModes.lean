import StationSplit
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

variable {q : Option Nat} {c : List Nat}

-- Actual points remain attached to the G, S, Y modes. F is the separate target list.
def ParkMode (T : RootedTree) (y h : Nat) (P : List ParkEntry) (A : Holes)
    (q : Option Nat) (e : Wire) :=
  (e.1.1=false ∧ A e.1.2=true ∧
    (SideAt T y 1 e.1.2 ∨ (1<h ∧ SideAt T y h e.1.2) ∨
      (2≤h ∧ q≠none ∧ e.1.2=ascent T y 2 ∧ (1,e.2)∈P))) ∨
  (e.1.1=true ∧ A e.1.2=true ∧ level T y e.1.2=0 ∧ 1∈layers P ∧ 1<h ∧ (h,e.2)∈P)

structure StationModes (T : RootedTree) (y h : Nat) (P : List ParkEntry) (A : Holes)
    (q : Option Nat) (W : List Wire) (c : List Nat) : Prop where
  cover : Covers (fun z => z∈P.map Prod.snd) (W.map Prod.snd++c)
  support : Supported T y h P W q
  release : ∀ x, q=some x → A x=true ∧ level T y x=0
  unique : ((core T y h q++W).map Prod.fst).Nodup
  modes : ∀ e∈W, ParkMode T y h P A q e

theorem core_member {i} (lo : 0<i) (hi : i≤h) (T : RootedTree) (y : Nat) (q : Option Nat) :
    supplyHome T y q (ascent T y i)∈core T y h q :=
  List.mem_map.mpr ⟨_,mainRange_mem.mpr ⟨i,lo,by omega,rfl⟩,rfl⟩

theorem StationModes.of_plan {a l : List Supply}
    (sp : RearSpan T y s h A) (ns : s≠T.root) (pk : Good T y P) (low : ∀ e∈P, e.1≤h)
    (sup : Supported T y h P R q)
    (plan : RearPlan T y h P A (core T y h q ++ R) a l c) : StationModes T y h P A q R c := by
  have ax := sp.axis ns
  have cov := plan.tasks
  rw [List.map_append,core_targets] at cov
  have park := (rear_covers ax pk).mp cov
  have nd := (nodup_append_iff.mp plan.distinct).1
  refine ⟨park,sup,?_,nd,?_⟩
  · rintro x rfl
    have two := (sup x rfl).1
    have m := core_member (by decide : 0<2) two T y (some x)
    simp only [supplyHome,if_true] at m
    have can := (plan.pair _ (List.mem_append_left _ m)).2
    have eq := (sp.center (P:=P) (by decide) two).2.1
    have r := sp.rear_release pk (x:=x) (v:=ascent T y 2) can (by omega)
    exact ⟨r.1,r.2.1⟩
  · rintro ⟨⟨flag,x⟩,z⟩ m
    have mz : z∈P.map Prod.snd := (park.2 z).mp (List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩))
    obtain ⟨⟨i,t⟩,p,eq⟩ := List.mem_map.mp mz
    change t=z at eq
    subst t
    have li : i≤h := low _ p
    have zi : level T y z=i := parking_projection (ascent_spine sp.start) (pk.1 _ p).2
    obtain ⟨lx,can⟩ := plan.pair _ (List.mem_append_right _ m)
    change level T y x≤h at lx
    cases flag with
    | true =>
      obtain ⟨free,zero,one,lt⟩ := sp.rear_release pk (x:=x) (v:=z) can (by omega)
      have ih : i=h := Nat.le_antisymm li (Nat.le_of_not_lt (fun bad =>
        sp.narrow _ _ (pk.1 _ p).2 (by omega) bad))
      exact .inr ⟨rfl,free,zero,one,by omega,ih ▸ p⟩
    | false =>
      have ini : A x=true ∧ 0<level T y x := can
      refine .inl ⟨rfl,ini.1,?_⟩
      by_cases eq : x=ascent T y (level T y x)
      · have no : Own x∉core T y h q := by
          intro own
          rw [List.map_append] at nd
          exact (nodup_append_iff.mp nd).2.2 _ (List.mem_map.mpr ⟨_,own,rfl⟩) _
            (List.mem_map.mpr ⟨_,m,rfl⟩) rfl
        have mm := core_member ini.2 lx T y q
        rw [← eq] at mm
        cases q with
        | none => exact False.elim (no mm)
        | some a =>
          have two : x=ascent T y 2 := Classical.byContradiction fun ne =>
            no (by simpa [supplyHome,ne] using mm)
          obtain ⟨le,v,mv,pay⟩ := sup a rfl
          have key := same_key nd (List.mem_append_right _ m) (List.mem_append_right _ pay)
            (show (false,x)=(false,ascent T y 2) by rw [two])
          have zv : z=v := congrArg Prod.snd key
          exact .inr (.inr ⟨le,by simp,two,by rw [zv]; exact mv⟩)
      have side := side_at_level sp.start ini.2 (Nat.lt_of_le_of_lt lx ax.strict) rfl eq
      by_cases one : level T y x=1
      · exact .inl (one ▸ side)
      have top : level T y x=h := by
        obtain ⟨v,pv,_⟩ := side
        exact Nat.le_antisymm lx (Nat.le_of_not_lt (sp.narrow _ _ pv (by omega)))
      exact .inr (.inl ⟨by omega,top ▸ side⟩)

#print axioms core_member
#print axioms StationModes.of_plan

end P2775Temporal
