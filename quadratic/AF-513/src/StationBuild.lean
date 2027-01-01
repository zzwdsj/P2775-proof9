import StationModes
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

variable {q : Option Nat} {c : List Nat}

theorem StationModes.build (m : StationModes T y h P A q R c)
    (ax : Axis T y s h) (pk : Good T y P) (va : ValidHoles T.cutTree A)
    (span : h=0 ∨ RearSpan T y s h A) (low : ∀ e∈P, e.1≤h) (a l : Nat) :
    let L := core T y h q++R
    RearPlan T y h P A L (pickStock T y s h P A L true a) (pickStock T y s h P A L false l) c := by
  have first : ∀ x, q=some x → 2≤h ∧ 1∈layers P := by
    intro x e
    obtain ⟨two,z,p,_⟩ := m.support x e
    exact ⟨two,List.mem_map.mpr ⟨_,p,rfl⟩⟩
  apply build_picks ax pk va m.unique
  · rw [List.map_append,core_targets]
    exact (rear_covers ax pk).mpr m.cover
  · intro e me
    rcases List.mem_append.mp me with homeM|pay
    · obtain ⟨v,mv,rfl⟩ := List.mem_map.mp homeM
      obtain ⟨i,lo,hi,rfl⟩ := mainRange_mem.mp mv
      rcases span with hz|sp
      · omega
      have ci := sp.center (P:=P) lo (by omega : i≤h)
      have own : level T y (ascent T y i)≤h ∧
          CanSend T y P A (false,ascent T y i) (ascent T y i) :=
        ⟨by omega,ci.2.2,show 0<level T y (ascent T y i) by omega⟩
      cases q with
      | none => exact own
      | some x =>
        simp only [supplyHome]
        split
        · rename_i eq
          obtain ⟨free,zero⟩ := m.release _ rfl
          obtain ⟨two,one⟩ := first _ rfl
          have proj := (sp.center (P:=P) (by decide) two).2.1
          rw [eq]
          exact ⟨show level T y x≤h by omega,.inl ⟨free,show ¬0<level T y x by omega⟩,
            1,one,show level T y x<1 by omega,show 1<level T y (ascent T y 2) by omega⟩
        · exact own
    · have dest := (m.cover.2 e.2).mp (List.mem_append_left _ (List.mem_map.mpr ⟨_,pay,rfl⟩))
      rcases m.modes _ pay with ⟨flag,free,kind⟩|⟨flag,free,zero,one,lt,payS⟩
      · rw [CanSend,flag,if_neg (by decide)]
        refine ⟨?_,free,?_⟩
        · rcases kind with g|⟨_,t⟩|⟨two,_,eq,_⟩
          · rw [g.level_eq ax.vy]
            rcases span with hz|sp
            · obtain ⟨v,hv,_⟩ := List.mem_map.mp dest
              have := (pk.1 _ hv).1
              have := low _ hv
              omega
            · exact sp.positive
          · rw [t.level_eq ax.vy]; exact Nat.le_refl _
          · rw [eq,show level T y (ascent T y 2)=2 from
              spine_project (ascent_spine ax.vy) (Nat.le_trans two ax.bound)]
            exact two
        · rcases kind with g|⟨lt,t⟩|⟨two,_,eq,_⟩
          · rw [g.level_eq ax.vy]; decide
          · rw [t.level_eq ax.vy]; omega
          · rw [eq,show level T y (ascent T y 2)=2 from
              spine_project (ascent_spine ax.vy) (Nat.le_trans two ax.bound)]
            decide
      · have proj : level T y e.2=h := parking_projection (ascent_spine ax.vy) (pk.1 _ payS).2
        rw [CanSend,if_pos flag]
        exact ⟨by omega,.inl ⟨free,by omega⟩,1,one,by omega,by omega⟩

theorem StationModes.size (m : StationModes T y h P A q R c) (ax : Axis T y s h)
    (pk : Good T y P) : R.length+c.length=P.length := by
  have p := same_points m.cover.1
    (nodup_append_iff.mp (taskVertices_nodup (ascent_spine ax.vy) pk)).2.1 m.cover.2
  simpa using p.length_eq

theorem StationModes.extract {a l : List Supply}
    (ax : Axis T y s h) (span : h=0 ∨ RearSpan T y s h A)
    (pk : Good T y P) (low : ∀ e∈P, e.1≤h)
    (sup : Supported T y h P R q)
    (plan : RearPlan T y h P A (core T y h q ++ R) a l c) : StationModes T y h P A q R c := by
  rcases span with hz|sp
  · have cov := plan.tasks
    rw [List.map_append,core_targets] at cov
    have park := (rear_covers ax pk).mp cov
    refine ⟨park,sup,?_,(nodup_append_iff.mp plan.distinct).1,?_⟩
    · intro x eq
      have := (sup x eq).1
      omega
    · intro e me
      have mz := (park.2 e.2).mp (List.mem_append_left _ (List.mem_map.mpr ⟨_,me,rfl⟩))
      obtain ⟨v,mv,_⟩ := List.mem_map.mp mz
      have := (pk.1 _ mv).1
      have := low _ mv
      omega
  · exact StationModes.of_plan sp ax.ne pk low sup plan

#print axioms StationModes.build
#print axioms StationModes.size
#print axioms StationModes.extract

end P2775Temporal
