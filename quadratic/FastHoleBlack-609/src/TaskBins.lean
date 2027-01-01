import PulseRows
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}
variable {es : List Receipt} {e : Receipt} {P : List Pulse} {q : Pulse} {Y : List Nat}
variable {M R : PairList Nat} {u k X U V : List Nat} {F : List Wire} {b : List Supply} {c : Nat}

theorem task_class (vs : T.valid s) (good : Good T s Q) (task : Tasks T s Q x)
    (ix : level T s x=i) : x=ascent T s i ∨ (i,x)∈Q := by
  rcases List.mem_append.mp task with m|m
  · obtain ⟨j,_,hi,rfl⟩ := mainRange_mem.mp m
    exact .inl (congrArg _ ((center_level vs (i:=j) (by omega)).1.symm.trans ix))
  · obtain ⟨⟨j,y⟩,h,rfl⟩ := List.mem_map.mp m
    have eq : level T s y=j := parking_projection (ascent_spine vs) (good.1 _ h).2
    rw [← ix,eq]
    exact .inr h
#print axioms task_class

theorem task_bin (vs : T.valid s) (good : Good T s Q) (lo : 0<i) (hi : i≤T.dep s)
    (cov : Covers (Tasks T s Q) X) :
    (binAt T s X i).length=1+stopAt Q i ∧
    weight (radial T s) (binAt T s X i)=stopAt Q i := by
  have nd : (binAt T s X i).Nodup := List.filter_sublist.nodup cov.1
  have c := center_level vs hi
  have mc : ascent T s i∈binAt T s X i :=
    bin_mem.mpr ⟨(cov.2 _).mpr (List.mem_append_left _ (mainRange_mem.mpr
      ⟨i,lo,by omega,rfl⟩)),c.1⟩
  have cl (x) (m : x∈binAt T s X i) :=
    task_class vs good ((cov.2 _).mp (bin_mem.mp m).1) (bin_mem.mp m).2
  by_cases st : i∈layers Q
  · obtain ⟨⟨r,z⟩,mz,eq⟩ := List.mem_map.mp st
    change r=i at eq
    subst r
    have p := (good.1 _ mz).2
    have lz : level T s z=i := parking_projection (ascent_spine vs) p
    have rz : radial T s z=1 := by unfold radial; rw [lz]; exact p.edge.2.2
    have ne : ascent T s i≠z := by intro h; rw [← h,c.2] at rz; contradiction
    have n : (layers Q).Nodup := (layers_ordered good).imp fun h => Nat.ne_of_lt h
    have pm : (binAt T s X i).Perm [ascent T s i,z] := by
      apply same_points nd (by simp [ne])
      intro x
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · intro m
        exact (cl _ m).imp_right fun h => congrArg Prod.snd (same_key (f:=Prod.fst) (l:=Q) (a:=(i,x)) (b:=(i,z)) n h mz rfl)
      · rintro (rfl|rfl)
        · exact mc
        · exact bin_mem.mpr ⟨(cov.2 _).mpr (List.mem_append_right _
            (List.mem_map.mpr ⟨_,mz,rfl⟩)),lz⟩
    rw [pm.length_eq,weight,weight_perm pm]
    simp [c.2,rz,stopAt,st]
  · have pm : (binAt T s X i).Perm [ascent T s i] := by
      apply same_points nd (by simp)
      intro x
      rw [List.mem_singleton]
      exact ⟨fun m => (cl _ m).resolve_right (fun h => st (List.mem_map.mpr ⟨_,h,rfl⟩)),
        by rintro rfl; exact mc⟩
    rw [pm.length_eq,weight,weight_perm pm]
    simp [c.2,stopAt,st]
#print axioms task_bin

theorem Schedule.row_bounds (sch : Schedule T s Q P Y) (vs : T.valid s) (mq : q∈P)
    (hi : q.idx≤T.dep s) (st : q.stop=stopAt Q q.idx) :
    atLevel (level T s) Y q.idx+q.use.length=1+q.stop ∧
    q.emit.length≤1+q.stop ∧
    (if q.emit.length=2 then 1 else 0)≤weight (radial T s) q.emit := by
  let L := binAt T s (Y++P.flatMap Pulse.use) q.idx
  have size : L.length=1+q.stop ∧ weight (radial T s) L=q.stop := by
    rw [st]; exact task_bin vs sch.good (sch.pos _ mq) hi sch.cover
  have bit : q.stop≤1 := by rw [st,stopAt]; split <;> decide
  have nd : q.emit.Nodup := by
    obtain ⟨a,b,h⟩ := List.mem_iff_append.mp mq
    have u := sch.unique
    rw [h,List.flatMap_append,List.flatMap_cons] at u
    exact (nodup_append_iff.mp (nodup_append_iff.mp u).2.1).1
  have sub : q.emit ⊆ L := by
    intro x mx
    have task := sch.real x (List.mem_flatMap.mpr ⟨_,mq,mx⟩)
    exact bin_mem.mpr ⟨(sch.cover.2 _).mpr task,sch.ordered.2 _ mq _ (List.mem_append_right _ mx)⟩
  have pm := split_subset nd (show L.Nodup from List.filter_sublist.nodup sch.cover.1) sub
  have len := pm.length_eq
  rw [List.length_append] at len
  refine ⟨?_,by omega,?_⟩
  · rw [← (sch.ordered.pulse mq).2,atLevel,atLevel,← List.countP_append,
      List.countP_eq_length_filter]
    exact size.1
  · split
    · rename_i eq
      have empty := List.length_eq_zero_iff.mp
        (show (L.filter (fun z => !q.emit.contains z)).length=0 by omega)
      rw [empty,List.append_nil] at pm
      rw [weight,← weight_perm pm]
      change 1≤weight (radial T s) L
      omega
    · exact Nat.zero_le _
#print axioms Schedule.row_bounds

end Scan
end P2775Temporal
