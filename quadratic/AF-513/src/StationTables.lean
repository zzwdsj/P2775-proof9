import StationRemainder
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

variable {o t : Bins}

theorem supply_perm {l r : List Supply} (nl : l.Nodup) (nr : r.Nodup)
    (eq : ∀ b, b∈l ↔ b∈r) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact .nil
    | cons x r => have := eq x; simp at this
  | cons x l ih =>
    have perm := List.perm_cons_erase ((eq x).mp (.head _))
    have n := List.nodup_cons.mp (perm.nodup_iff.mp nr)
    refine (List.Perm.cons x (ih (List.nodup_cons.mp nl).2 n.2 ?_)).trans perm.symm
    intro z
    have h := (eq z).trans perm.mem_iff
    by_cases e : z=x
    · subst z; simp [(List.nodup_cons.mp nl).1,n.1]
    · simpa [e] using h

theorem StationModes.names_perm (m : StationModes T y h P A q R c)
    (sp : RearSpan T y s h A) (ns : s≠T.root) (pk : Good T y P) (low : ∀ e∈P, e.1≤h)
    (va : ValidHoles T.cutTree A) (inv : Inventory T y s h A o) (f : Bool) :
    (rowStock T y h P A (core T y h q++R) f).Perm (names T y h P f (stillHere R q o)) := by
  have ax := sp.axis ns
  obtain ⟨nd,mem⟩ := row_ok ax pk va (core T y h q++R) f
  apply supply_perm nd (inv.names_nd ax pk R q f)
  rintro ⟨b,x⟩
  cases b with
  | false => rw [m.initial_row sp ns pk va,mem_initial inv]
  | true =>
    rw [mem_release inv,rel_mem]
    by_cases zero : level T y x=0
    · have no : ¬Before T y h P x := fun t => Nat.ne_of_gt (before_pos ax pk t) zero
      rw [m.y_row ax pk va zero]
      simp [no,zero]
    by_cases task : Before T y h P x
    · rw [m.release_row sp ns pk low va task]
      simp [task,zero]
    · have pos : 0<level T y x := by omega
      rw [mem]
      simp [StockTest,RearStock,zero,task,pos]

def Bins.prices (o : Bins) (T : RootedTree) (y s h : Nat) : Bins :=
  let v := fun x => T.cutTree.distance (ascent T y 1) x + (h-1)
  ⟨o.G.map v,o.S.map (T.cutTree.distance s),o.Y.map v⟩

def Bins.row (o : Bins) (h : Nat) (ls : List Nat) (f : Bool) :=
  o.side f ++ (o.turn ls f ++ relPrices h ls f)

def rates (T : RootedTree) (s : Nat) (l : List Supply) :=
  (l.map Prod.snd).map (T.cutTree.distance s)

theorem Inventory.prices (inv : Inventory T y s h A o) (ax : Axis T y s h) (pos : 0<h)
    (pk : Good T y P) (low : ∀ e∈P, e.1≤h) (R : List Wire) (q : Option Nat) (f : Bool) :
    rates T s (names T y h P f (stillHere R q o)) =
      ((stillHere R q o).prices T y s h).row h (layers P) f := by
  let t := stillHere R q o
  let v := fun x => T.cutTree.distance (ascent T y 1) x + (h-1)
  have eg : t.G.map (T.cutTree.distance s)=t.G.map v := List.map_congr_left fun x mx =>
    ax.side_depth pos ((inv.peer.mem _).mp (List.mem_filter.mp mx).1).2
  have ey : t.Y.map (T.cutTree.distance s)=t.Y.map v := List.map_congr_left fun x mx =>
    ax.turn_depth pos ((inv.turn.mem _).mp (List.mem_filter.mp mx).1).2
  have a : (t.side f).map (T.cutTree.distance s)=(t.prices T y s h).side f := by
    cases f <;> simp [Bins.side,Bins.prices,eg,v]
  have b : (t.turn (layers P) f).map (T.cutTree.distance s)=(t.prices T y s h).turn (layers P) f := by
    unfold Bins.turn
    split
    · exact ey
    · rfl
  simp only [rates,names,List.map_append,List.map_map,Function.comp_def,List.map_id_fun,
    Bins.row,rel_cost ax pk low]
  dsimp only [t] at a b
  rw [a,b]

theorem StationModes.tables (m : StationModes T y h P A q R c)
    (sp : RearSpan T y s h A) (ns : s≠T.root) (pk : Good T y P) (low : ∀ e∈P, e.1≤h)
    (va : ValidHoles T.cutTree A) (inv : Inventory T y s h A o) (f : Bool) :
    (rates T s (rowStock T y h P A (core T y h q++R) f)).Perm
      (((stillHere R q o).prices T y s h).row h (layers P) f) := by
  rw [← inv.prices (sp.axis ns) sp.positive pk low R q f]
  exact ((m.names_perm sp ns pk low va inv f).map Prod.snd).map _

#print axioms supply_perm
#print axioms StationModes.names_perm
#print axioms Inventory.prices
#print axioms StationModes.tables

end P2775Temporal
