import ReadPair
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

open Pay
variable {r z : Slot} {o t : Bins}

theorem StationModes.extract_slots (m : StationModes T y h P A q R c) (inv : Inventory T y s h A o)
    (sp : RearSpan T y s h A) (ns : s≠T.root) (pk : Good T y P) (low : ∀ e∈P, e.1≤h) :
    ∃ r z, P=stops h r z ∧ Slots T y h o r z ∧ r.relay=q ∧
      R.Perm (wires T y r z) ∧ c.Perm (loans r z) ∧
      Draw o (spent r z) (stillHere (wires T y r z) r.relay o) := by
  obtain ⟨r,z,shape,a,rel,sw,sl⟩ := m.pair inv sp ns pk low
  subst P q
  have ax := sp.axis ns
  have cov := slot_cover ax pk
  obtain ⟨nw,nl,_⟩ := nodup_append_iff.mp cov.1
  obtain ⟨rest,pr⟩ := pull_wires sw nw
  have old := m.size ax pk
  have np := (nodup_append_iff.mp (taskVertices_nodup (ascent_spine ax.vy) pk)).2.1
  have len := (same_points cov.1 np cov.2).length_eq
  have pl := split_subset nl (nodup_append_iff.mp m.cover.1).2.1 sl
  have l := pl.length_eq
  have u := pr.length_eq
  simp only [List.length_append,List.length_map] at len l u
  have pw : R.Perm (wires T y r z) := by
    rw [List.length_eq_zero_iff.mp (show rest.length=0 by omega),List.append_nil] at pr
    exact pr
  have pc : c.Perm (loans r z) := by
    have nil := List.length_eq_zero_iff.mp
      (show (c.filter fun x => !(loans r z).contains x).length=0 by omega)
    rwa [nil,List.append_nil] at pl
  have nd := ((pw.append_left (core T y h r.relay)).map Prod.fst).nodup_iff.mp m.unique
  exact ⟨r,z,rfl,a,rfl,pw,pc,a.draw ax inv nd⟩

theorem Draw.tables {b t' : Bins} (d : Draw o b t) (e : Draw o b t')
    (T : RootedTree) (y s h : Nat) (ls : List Nat) (f : Bool) :
    (tariffs T y s h t ls f).Perm (tariffs T y s h t' ls f) := by
  obtain ⟨g,z,w⟩ := d.rest_perm e
  apply List.Perm.append
  · cases f
    · exact .refl _
    · exact (g.map _).append (z.map _)
  · apply List.Perm.append_right
    unfold Bins.turn
    split
    · exact w.map _
    · exact .refl _

def ArrayCost (T : RootedTree) (y s h : Nat) (ls : List Nat) (t : Bins)
    (a l fee total : Nat) :=
  let row := tariffs T y s h t ls
  a≤(row true).length ∧ l≤(row false).length ∧ total=fee+bill (row true) a+bill (row false) l

theorem Slots.priced (a : Slots T y h o r z) (inv : Inventory T y s h A o)
    (sp : RearSpan T y s h A) (ns : s≠T.root) (va : ValidHoles T.cutTree A)
    (draw : Draw o (spent r z) t) (k l n : Nat) :
    let P := stops h r z
    let R := core T y h r.relay ++ wires T y r z
    let u := pickStock T y s h P A R true k
    let v := pickStock T y s h P A R false l
    (u.length=k ∧ v.length=l ∧ rearPrice T s R u v (loans r z)=n) ↔
      ArrayCost T y s h (payLayers h r.kind z.kind) t k l
        (internalFee T y s h r.relay (wires T y r z) (loans r z)) n := by
  obtain ⟨pk,low⟩ := a.good sp.positive
  have m := a.build inv sp ns draw
  have old := a.draw (sp.axis ns) inv m.unique
  have p (f : Bool) := (m.tables sp ns pk low va inv f).trans
    (old.tables draw T y s h (layers (stops h r z)) f)
  simp only [slot_layers] at p
  simp only [ArrayCost,pickStock,rearPrice,internalFee,rank_bill (p true),rank_bill (p false)]
  apply and_congr_right
  intro ra
  apply and_congr_right
  intro rl
  rw [stock_bill (p true) ra,stock_bill (p false) rl]
  omega

#print axioms StationModes.extract_slots
#print axioms Draw.tables
#print axioms Slots.priced

end P2775Temporal
