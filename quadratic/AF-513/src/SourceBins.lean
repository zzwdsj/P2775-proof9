import TaskBins
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}
variable {es : List Receipt} {e : Receipt} {P : List Pulse} {q : Pulse} {Y : List Nat}

-- All fields come from a selected real plan, its matrix and its calendar.
structure Layout (T : RootedTree) (s : Nat) (A : Holes) where
  entry : EntryState
  Q : List ParkEntry
  F : List Wire
  b : List Supply
  u : List Nat
  k : List Nat
  E : Holes
  X : List Nat
  Y : List Nat
  P : List Pulse
  j : Nat
  d : Nat
  vs : T.valid s
  ns : s≠T.root
  va : ValidHoles T.cutTree A
  neg : entry.b≤0
  debt : Debt T s A entry.need E d j
  plan : FrontPlan T s Q E F u k b
  sel : Selected T s Q E F b
  nd : X.Nodup
  sources : ∀ x, x∈X ↔ (false,x)∈b++F.map Prod.fst
  total : X.length=entry.b.natAbs+Y.length
  sch : Schedule T s Q P Y
  cnt : Counts entry.a entry.l P
  indices : P.map Pulse.idx=List.range' 1 (T.dep s)
  stops : ∀ q∈P, q.stop=stopAt Q q.idx

def Layout.side (L : Layout T s A) (i : Nat) :=
  picked T s A i (L.b++L.F.map Prod.fst)
def Layout.ledger (L : Layout T s A) :=
  book T s L.X L.Y (L.P.flatMap Pulse.emit) (L.P.flatMap Pulse.use)
    L.entry.b.natAbs (L.entry.a+L.entry.l)
def Layout.limit (L : Layout T s A) (i : Nat) :=
  weight (radial T s) (binAt T s L.X i)+(if i=L.j then L.d else 0)
def Layout.pick (L : Layout T s A) (q : Pulse) : Pick :=
  ⟨giveAt L.j q.idx,(L.side q.idx).length,q.stop,q.use.length,q.emit.length⟩

theorem Layout.source_bin (L : Layout T s A) (lo : 0<i) (hi : i≤T.dep s) :
    atLevel (level T s) L.X i=(L.E (ascent T s i)).toNat+(L.side i).length ∧
    weight (radial T s) (binAt T s L.X i)=weight (radial T s) (L.side i) := by
  let c := ascent T s i
  have hc : c∈L.X ↔ L.E c=true := (L.sources _).trans (plan_center L.vs L.plan L.sel lo hi)
  have side (x) : x∈L.side i ↔ x∈L.X ∧ level T s x=i ∧ x≠c := by
    rw [L.sources]
    exact plan_sides L.vs L.ns L.va L.debt L.plan i x
  have ns : (L.side i).Nodup := List.filter_sublist.nodup (side_index L.va s i).unique
  have nd : (binAt T s L.X i).Nodup := List.filter_sublist.nodup L.nd
  have center := center_level L.vs hi
  have count : atLevel (level T s) L.X i=(binAt T s L.X i).length :=
    List.countP_eq_length_filter
  rw [count]
  cases h : L.E c with
  | true =>
    have pm : (binAt T s L.X i).Perm (c::L.side i) := by
      apply same_points nd (List.nodup_cons.mpr ⟨fun m => ((side _).mp m).2.2 rfl,ns⟩)
      intro x
      rw [bin_mem,List.mem_cons,side]
      by_cases a : x=c
      · subst x
        exact ⟨fun _ => .inl rfl,fun _ => ⟨hc.mpr h,center.1⟩⟩
      · exact ⟨fun m => .inr ⟨m.1,m.2,a⟩,fun m => ⟨(m.resolve_left a).1,(m.resolve_left a).2.1⟩⟩
    rw [pm.length_eq,weight,weight_perm pm]
    simp [c,weight,center.2,Nat.add_comm]
  | false =>
    have pm : (binAt T s L.X i).Perm (L.side i) := by
      apply same_points nd ns
      intro x
      rw [bin_mem,side]
      refine ⟨fun m => ⟨m.1,m.2,?_⟩,fun m => ⟨m.1,m.2.1⟩⟩
      intro eq
      subst x
      exact Bool.false_ne_true (h.symm.trans (hc.mp m.1))
    rw [pm.length_eq]
    exact ⟨by simp,weight_perm pm _⟩
#print axioms Layout.source_bin

theorem Layout.side_present (L : Layout T s A) (mx : x∈L.X)
    (ix : level T s x=i) (pos : 0<radial T s x) : 0<(L.side i).length := by
  have hi := level_cap L.vs x
  have ne : x≠ascent T s i := by
    intro e
    rw [e,(center_level L.vs (i:=i) (by omega)).2] at pos
    omega
  have mem : x∈L.side i := (plan_sides L.vs L.ns L.va L.debt L.plan i x).mpr
    ⟨(L.sources _).mp mx,ix,ne⟩
  exact List.length_pos_of_mem mem
#print axioms Layout.side_present

theorem Layout.axes (L : Layout T s A) :
    OnAxis T s L.X ∧ OnAxis T s L.Y ∧ OnAxis T s (L.P.flatMap Pulse.emit) ∧
      OnAxis T s (L.P.flatMap Pulse.use) := by
  have pos (x) (m : Tasks T s L.Q x) : 0<level T s x :=
    task_vertex_positive (ascent_spine L.vs) L.sch.good m
  exact ⟨fun x m => (plan_source L.plan ((L.sources _).mp m)).2,
    fun x m => pos x ((L.sch.cover.2 x).mp (List.mem_append_left _ m)),
    fun x m => pos x (L.sch.real x m),
    fun x m => pos x ((L.sch.cover.2 x).mp (List.mem_append_right _ m))⟩
#print axioms Layout.axes

end Scan
end P2775Temporal
