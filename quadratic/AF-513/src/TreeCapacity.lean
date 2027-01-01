import ForwardTrace
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

variable {T : RootedTree} {s : Nat} {A : Holes}

theorem row_room (vs : T.valid s) (va : ValidHoles T.cutTree A)
    (lo : 0<i) (hi : i≤T.dep s) :
    let X := binAt T s T.vertices i
    let r := row T s A i
    targets r≤X.length ∧ 1+r.side.length≤X.length ∧ holes r≤X.length := by
  intro X r
  let w := ascent T s i
  have mw : w∈X := bin_mem.mpr ⟨(ascent_level vs hi).1,(center_level vs hi).1⟩
  have sub : w::sideHoles T s A i ⊆ X := by
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact mw
    · obtain ⟨h,e,_⟩ := ((side_index va s i).mem x).mp m
      exact bin_mem.mpr ⟨va _ h,e⟩
  have nd : (w::sideHoles T s A i).Nodup := List.nodup_cons.mpr
    ⟨fun m => (((side_index va s i).mem _).mp m).2.2 rfl,(side_index va s i).unique⟩
  have size : 1+r.side.length≤X.length := by
    have := distinct_length nd sub
    simp only [r,row,List.length_map,List.length_cons] at *
    omega
  refine ⟨?_,size,by unfold holes; cases r.realHole <;> simp <;> omega⟩
  by_cases e : r.canStop=1
  · obtain ⟨z,p⟩ := (row_stop vs lo (A:=A)).mp e
    have side : SideAt T s i z := ⟨z,p,branch_self p.edge.2.2⟩
    have mz : z∈X := bin_mem.mpr ⟨p.edge.2.1,side.level_eq vs⟩
    have ne : z≠w := side.off
    have len := distinct_length (l:=[z,w]) (w:=X) (by simp [ne]) (by simp [mz,mw])
    simpa [targets,e] using len
  · have bit : r.canStop≤1 := by simp only [r,row]; split <;> omega
    unfold targets; omega
#print axioms row_room

theorem tree_capacity (vs : T.valid s) (f : Layer → Nat)
    (part : ∀ i, 0<i → i≤T.dep s → f (row T s A i)≤(binAt T s T.vertices i).length) :
    ((rows T s A).map f).sum<T.vertices.length := by
  let xs := List.range' 1 (T.dep s)
  let v := binAt T s T.vertices
  have nd : (xs.flatMap v).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => List.filter_sublist.nodup T.nd,?_⟩
    have un : xs.Nodup := List.nodup_range'
    exact un.imp (by
      intro i j ne x mx y my eq
      subst y
      exact ne ((bin_mem.mp mx).2.symm.trans (bin_mem.mp my).2))
  have sn : s∉xs.flatMap v := by
    intro m
    obtain ⟨i,mi,h⟩ := List.mem_flatMap.mp m
    have := (List.mem_range'_1.mp mi).1
    have e : level T s s=0 := (center_level vs (Nat.zero_le _)).1
    have := (bin_mem.mp h).2
    omega
  have sub : s::xs.flatMap v ⊆ T.vertices := by
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact vs
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp m
    exact (bin_mem.mp h).1
  have len := distinct_length (List.nodup_cons.mpr ⟨sn,nd⟩) sub
  rw [List.length_cons] at len
  suffices ∀ l : List Nat, l ⊆ xs →
      ((l.map (row T s A)).map f).sum≤(l.flatMap v).length from
    Nat.lt_of_le_of_lt (this xs (fun _ m => m)) len
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro sub
    obtain ⟨a,b⟩ := List.mem_range'_1.mp (sub (.head _))
    rw [List.map_cons,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (part i a (by omega)) (ih fun _ h => sub (.tail _ h))
#print axioms tree_capacity

theorem capacity_totals (vs : T.valid s) (va : ValidHoles T.cutTree A) :
    let rs := rows T s A
    (rs.map targets).sum<T.vertices.length ∧ (rs.map holes).sum<T.vertices.length ∧
      (rs.map (fun r => 1+r.side.length)).sum<T.vertices.length :=
  ⟨tree_capacity vs _ (fun _ lo hi => (row_room vs va lo hi).1),
    tree_capacity vs _ (fun _ lo hi => (row_room vs va lo hi).2.2),
    tree_capacity vs _ (fun _ lo hi => (row_room vs va lo hi).2.1)⟩
#print axioms capacity_totals

end Scan
end P2775Temporal
