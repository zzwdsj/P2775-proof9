import ReceiptTasks
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}
variable {es : List Receipt} {e : Receipt} {P : List Pulse} {q : Pulse} {Y : List Nat}

theorem join_sub {α β : Type} {L : List α} {f g : α → List β}
    (h : ∀ a∈L, (f a).Sublist (g a)) : (L.flatMap f).Sublist (L.flatMap g) := by
  induction L with
  | nil => exact List.nil_sublist _
  | cons a L ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h _ (.head _)).append (ih fun b m => h b (.tail _ m))
#print axioms join_sub

theorem join_parts {α β : Type} {L : List α} {f g h : α → List β}
    (eq : ∀ e∈L, f e++g e=h e) :
    (L.flatMap f++L.flatMap g).Perm (L.flatMap h) := by
  induction L with
  | nil => exact .refl _
  | cons e L ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,← eq _ (.head _)]
    simp only [List.append_assoc]
    apply List.Perm.append_left
    exact (List.perm_append_comm_assoc _ _ _).trans
      ((ih fun a m => eq _ (.tail _ m)).append_left _)
#print axioms join_parts

theorem Replay.indices (g : Replay T s A t (rows T s A) es n) :
    es.map (fun e => e.layer.idx)=List.range' 1 (T.dep s) := by
  have idx := congrArg (List.map Layer.idx) g.layers
  rw [row_indices,List.map_map] at idx
  exact idx
#print axioms Replay.indices

variable {B : Receipt → Parcel}

theorem Replay.calendar (g : Replay T s A t (rows T s A) es n)
    (h : ∀ e∈es, Filled T s e (B e)) :
    Calendar T s (es.flatMap fun e => (B e).park) (es.map fun e => (B e).pulse) := by
  have order : es.Pairwise (fun e f => e.layer.idx<f.layer.idx) := by
    have h' : (es.map fun e => e.layer.idx).Pairwise (· < ·) := by
      rw [g.indices]; exact List.pairwise_lt_range'
    exact List.pairwise_map.mp h'
  have ix (e) (m : e∈es) : (B e).pulse.idx=e.layer.idx :=
    congrArg Prod.fst (h e m).key.symm
  have st (e) (m : e∈es) : (B e).pulse.stop=e.pick.stop :=
    congrArg (fun a => a.2.1) (h e m).key.symm
  constructor
  · constructor
    · intro b m
      obtain ⟨e,me,hb⟩ := List.mem_flatMap.mp m
      exact (h e me).good.1 b hb
    · apply List.pairwise_flatMap.mpr
      refine ⟨fun e m => (h e m).good.2,order.imp_of_mem ?_⟩
      intro e f me mf lt b mb c mc
      rwa [(h e me).parkAt b mb,(h f mf).parkAt c mc]
  · intro i
    constructor
    · intro mi
      obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mi
      obtain ⟨e,me,hb⟩ := List.mem_flatMap.mp mb
      exact ⟨_,List.mem_map.mpr ⟨e,me,rfl⟩,(st e me).trans
        ((h e me).occurs.mp (List.ne_nil_of_mem hb)),(ix e me).trans ((h e me).parkAt b hb).symm⟩
    · rintro ⟨q,mq,sq,rfl⟩
      obtain ⟨e,me,rfl⟩ := List.mem_map.mp mq
      obtain ⟨b,mb⟩ := List.exists_mem_of_ne_nil _ ((h e me).occurs.mpr ((st e me).symm.trans sq))
      exact List.mem_map.mpr ⟨b,List.mem_flatMap.mpr ⟨_,me,mb⟩,
        ((h e me).parkAt b mb).trans (ix e me).symm⟩
  · constructor
    · apply List.pairwise_map.mpr
      exact order.imp_of_mem fun me mf lt => by rwa [ix _ me,ix _ mf]
    · intro q mq x mx
      obtain ⟨e,me,rfl⟩ := List.mem_map.mp mq
      rw [ix e me]
      apply (h e me).levelAt
      rcases List.mem_append.mp mx with m|m
      · rw [← (h e me).split]; exact List.mem_append_left _ m
      · exact (h e me).emits.subset m
  · intro q mq
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp mq
    have mi : e.layer.idx∈List.range' 1 (T.dep s) := g.indices ▸ List.mem_map.mpr ⟨e,me,rfl⟩
    rw [ix e me]
    exact (List.mem_range'_1.mp mi).1
#print axioms Replay.calendar


theorem Replay.task_list (g : Replay T s A t (rows T s A) es n) (B : Receipt → Parcel) :
    (es.flatMap fun e => tasksAt T s e (B e)).Perm
      (taskVertices (ascent T s) (T.dep s) (es.flatMap fun e => (B e).park)) := by
  have eq := join_parts (L:=es) (f:=fun e => [ascent T s e.layer.idx])
    (g:=fun e => (B e).park.map Prod.snd) (h:=fun e => tasksAt T s e (B e))
    (fun _ _ => rfl)
  rw [taskVertices,mainRange,List.map_flatMap,show 0+1=1 from rfl,← g.indices,List.map_map]
  have sing : ∀ L : List Receipt, (L.flatMap fun e => [ascent T s e.layer.idx])=
      L.map (ascent T s ∘ fun e => e.layer.idx) := by
    intro L
    induction L <;> simp_all only [List.flatMap_nil,List.map_nil,List.flatMap_cons,
      List.singleton_append,List.map_cons,Function.comp_apply]
  rw [sing] at eq
  exact eq.symm
#print axioms Replay.task_list

theorem Replay.parcel_schedule (g : Replay T s A t (rows T s A) es n)
    (vs : T.valid s) (h : ∀ e∈es, Filled T s e (B e)) :
    Schedule T s (es.flatMap fun e => (B e).park) (es.map fun e => (B e).pulse)
      (es.flatMap fun e => (B e).initial) := by
  have cal := g.calendar h
  have all := g.task_list B
  have nd := taskVertices_nodup (ascent_spine vs) cal.good
  have sub := join_sub (L:=es) (f:=fun e => (B e).pulse.emit)
    (g:=fun e => tasksAt T s e (B e)) (fun e m => (h e m).emits)
  have split := join_parts (L:=es) (f:=fun e => (B e).pulse.use)
    (g:=fun e => (B e).initial) (h:=fun e => tasksAt T s e (B e)) (fun e m => (h e m).split)
  have pm := List.perm_append_comm.trans (split.trans all)
  refine ⟨cal,?_,?_,?_⟩
  · rw [List.flatMap_map]
    exact sub.nodup (all.nodup_iff.mpr nd)
  · rw [List.flatMap_map]
    exact fun x mx => all.mem_iff.mp (sub.subset mx)
  · rw [List.flatMap_map]
    exact ⟨pm.nodup_iff.mpr nd,fun _ => pm.mem_iff⟩
#print axioms Replay.parcel_schedule

end Scan
end P2775Temporal
