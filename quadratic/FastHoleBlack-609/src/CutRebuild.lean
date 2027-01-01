import CutPlans
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}
variable {R U K I F : List Wire} {D : Holes}

namespace Divide
variable (d : Divide T y s h P Q)
include d

theorem blocks (a : Both T y s h P Q A B R U K I F) : Blocks T y s h P R U K I F := by
  obtain ⟨r,f⟩ := a
  have first : ∀ x, 0<level T s x → h<level T y x := by intro x; rw [d.proj]; omega
  constructor
  · intro e m
    have t := (r.tasks.2 e.2).mp (List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩))
    exact ⟨(r.pair e m).1,(d.before t).2⟩
  · intro e m
    have t := (f.tasks.2 e.2).mp (by simp only [List.mem_append]; exact .inl (.inl (List.mem_map.mpr ⟨_,m,rfl⟩)))
    have ini := r.ready _ (List.mem_map.mpr ⟨_,m,rfl⟩)
    exact ⟨ini.1.1,d.after t,ini.2⟩
  · intro e m
    have t := (f.tasks.2 e.2).mp (by simp only [List.mem_append]; exact .inl (.inr (List.mem_map.mpr ⟨_,m,rfl⟩)))
    have ini := r.locked _ (List.mem_map.mpr ⟨_,m,rfl⟩)
    exact ⟨ini.1.1,d.after t,ini.2⟩
  · intro e m
    have t := (r.tasks.2 e.2).mp (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩))
    exact ⟨first _ (f.borrow _ (List.mem_map.mpr ⟨_,m,rfl⟩)).2.2,(d.before t).2⟩
  · intro e m
    have t := (f.tasks.2 e.2).mp (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩))
    exact ⟨first _ (f.pair _ m).1,d.after t⟩

theorem rebuild (a : Both T y s h P Q A B R U K I F)
    (eq : ∀ x, 0<level T s x → A x=B x) :
    Routing T y (joinStops h P Q) A (laid R U K I F) := by
  have b := d.blocks a
  obtain ⟨r,f⟩ := a
  obtain ⟨nd,cov⟩ := (d.dest b).mpr ⟨r.tasks,f.tasks⟩
  refine ⟨?_,nd,cov,?_⟩
  · simp only [laid,List.map_append]
    refine nodup_append_iff.mpr ⟨r.distinct,f.distinct,?_⟩
    rintro x mx z mz rfl
    have low : level T y x.2≤h := by
      simp only [List.mem_append] at mx
      rcases mx with m|m|m
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
        exact (r.pair _ he).1
      · exact (r.ready _ m).1.1
      · exact (r.locked _ m).1.1
    have high : 0<level T s x.2 := by
      rcases List.mem_append.mp mz with m|m
      · exact (f.borrow _ m).2.2
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
        exact (f.pair _ he).1
    rw [d.proj] at high
    omega
  · intro e he
    simp only [laid,List.mem_append] at he
    rcases he with ((m|m|m)|(m|m))
    · exact (d.rear_time (b.inner _ m).2).mpr (r.pair _ m).2
    · have t := (f.tasks.2 e.2).mp (by simp only [List.mem_append]; exact .inl (.inl (List.mem_map.mpr ⟨_,m,rfl⟩)))
      have init := r.ready _ (List.mem_map.mpr ⟨_,m,rfl⟩)
      exact (d.send_out (b.openOut _ m).1 t).mpr ⟨init.1,.inl init.2⟩
    · have t := (f.tasks.2 e.2).mp (by simp only [List.mem_append]; exact .inl (.inr (List.mem_map.mpr ⟨_,m,rfl⟩)))
      exact (d.send_out (b.waitOut _ m).1 t).mpr
        ⟨(r.locked _ (List.mem_map.mpr ⟨_,m,rfl⟩)).1,.inr (f.waitFor _ (List.mem_map.mpr ⟨_,m,rfl⟩))⟩
    · have t := (r.tasks.2 e.2).mp (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩))
      exact (d.send_in (b.backIn _ m).1 t eq).mpr (f.borrow _ (List.mem_map.mpr ⟨_,m,rfl⟩))
    · exact (d.send_front (b.later _ m).1 eq).mpr (f.pair _ m)
end Divide

theorem match_wires {l : List Supply} {t : List Nat} (eq : l.length=t.length) :
    ∃ L : List Wire, L.map Prod.fst=l ∧ L.map Prod.snd=t := by
  induction l generalizing t with
  | nil =>
    have := List.length_eq_zero_iff.mp eq.symm
    subst t
    exact ⟨[],rfl,rfl⟩
  | cons b l ih =>
    cases t with
    | nil => simp at eq
    | cons v t =>
      obtain ⟨R,r,d⟩ := ih (by simpa using eq)
      exact ⟨(b,v)::R,by simp [r],by simp [d]⟩

-- CHECKPOINT Divide.rebuild 从两侧独立匹配重建同步时序、两种源互异及任务精确覆盖。match_wires 仅用长度匹配端点。
#print axioms Divide.blocks
#print axioms Divide.rebuild
end P2775Temporal
