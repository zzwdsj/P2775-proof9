import CutBlocks
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}
variable {R U K I F : List Wire} {D : Holes}

structure RearPlan (T : RootedTree) (y h : Nat) (P : List ParkEntry) (A : Holes)
    (R : List Wire) (a l : List Supply) (c : List Nat) : Prop where
  distinct : (R.map Prod.fst ++ (a++l)).Nodup
  tasks : Covers (Before T y h P) (R.map Prod.snd ++ c)
  pair : ∀ e∈R, level T y e.1.2≤h ∧ CanSend T y P A e.1 e.2
  ready : ∀ b∈a, RearStock T y h P A b ∧ Unlocked T y P b
  locked : ∀ b∈l, RearStock T y h P A b ∧ ¬Unlocked T y P b

structure FrontPlan (T : RootedTree) (s : Nat) (Q : List ParkEntry) (B : Holes)
    (F : List Wire) (u k : List Nat) (i : List Supply) : Prop where
  distinct : (i ++ F.map Prod.fst).Nodup
  tasks : Covers (Tasks T s Q) ((u++k) ++ F.map Prod.snd)
  pair : ∀ e∈F, FromFront T s Q B e.1 e.2
  borrow : ∀ b∈i, Lender T s B b
  waitFor : ∀ v∈k, Delayed T s Q v

def Both (T : RootedTree) (y s h : Nat) (P Q : List ParkEntry) (A B : Holes)
    (R U K I F : List Wire) :=
  RearPlan T y h P A R (U.map Prod.fst) (K.map Prod.fst) (I.map Prod.snd) ∧
  FrontPlan T s Q B F (U.map Prod.snd) (K.map Prod.snd) (I.map Prod.fst)

namespace Divide
variable (d : Divide T y s h P Q)
include d
theorem dest (b : Blocks T y s h P R U K I F) :
    Covers (Tasks T y (joinStops h P Q)) ((laid R U K I F).map Prod.snd) ↔
    Covers (Before T y h P) (R.map Prod.snd ++ I.map Prod.snd) ∧
    Covers (Tasks T s Q) ((U.map Prod.snd ++ K.map Prod.snd) ++ F.map Prod.snd) := by
  have perm := dst_blocks R U K I F
  have eq : Tasks T y (joinStops h P Q) = fun v => Before T y h P v ∨ Tasks T s Q v :=
    funext fun _ => propext d.tasks
  rw [eq]
  unfold Covers
  simp only [perm.nodup_iff,perm.mem_iff]
  apply split_covers
  · intro x a f
    exact Nat.not_lt_of_ge (d.before a).2 (d.after f)
  · intro x m f
    have hi := d.after f
    rcases List.mem_append.mp m with m|m
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
      exact Nat.not_lt_of_ge (b.inner _ he).2 hi
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
      exact Nat.not_lt_of_ge (b.backIn _ he).2 hi
  · intro x m a
    have hi := Nat.not_lt_of_ge (d.before a).2
    simp only [List.mem_append,List.mem_map] at m
    rcases m with ((⟨e,he,rfl⟩|⟨e,he,rfl⟩)|⟨e,he,rfl⟩)
    · exact hi (b.openOut _ he).2.1
    · exact hi (b.waitOut _ he).2.1
    · exact hi (b.later _ he).2

theorem separate (b : Blocks T y s h P R U K I F)
    (eq : ∀ x, 0<level T s x → A x=B x)
    (g : Routing T y (joinStops h P Q) A (laid R U K I F)) :
    Both T y s h P Q A B R U K I F := by
  have nd := g.sources
  simp only [laid,List.map_append] at nd
  obtain ⟨nr,nf,_⟩ := nodup_append_iff.mp nd
  obtain ⟨r,f⟩ := (d.dest b).mp ⟨g.unique,g.cover⟩
  have send := g.send
  simp only [laid,List.mem_append] at send
  refine ⟨⟨nr,r,?_,?_,?_⟩,⟨nf,f,?_,?_,?_⟩⟩
  · exact fun e m => ⟨(b.inner _ m).1,(d.rear_time (b.inner _ m).2).mp (send e (.inl (.inl m)))⟩
  · intro a m
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
    have t := (f.2 e.2).mp (by simp only [List.mem_append]; exact .inl (.inl (List.mem_map.mpr ⟨_,he,rfl⟩)))
    exact ⟨((d.send_out (b.openOut e he).1 t).mp (send e (.inl (.inr (.inl he))))).1,
      (b.openOut e he).2.2⟩
  · intro a m
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
    have t := (f.2 e.2).mp (by simp only [List.mem_append]; exact .inl (.inr (List.mem_map.mpr ⟨_,he,rfl⟩)))
    exact ⟨((d.send_out (b.waitOut e he).1 t).mp (send e (.inl (.inr (.inr he))))).1,
      (b.waitOut e he).2.2⟩
  · exact fun e he => (d.send_front (b.later e he).1 eq).mp (send e (.inr (.inr he)))
  · intro a m
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
    have t := (r.2 e.2).mp (List.mem_append_right _ (List.mem_map.mpr ⟨_,he,rfl⟩))
    exact (d.send_in (b.backIn e he).1 t eq).mp (send e (.inr (.inl he)))
  · intro v m
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
    have t := (f.2 e.2).mp (by simp only [List.mem_append]; exact .inl (.inr (List.mem_map.mpr ⟨_,he,rfl⟩)))
    exact ((d.send_out (b.waitOut e he).1 t).mp
      (send e (.inl (.inr (.inr he))))).2.resolve_left (b.waitOut e he).2.2
end Divide

-- CHECKPOINT Divide.separate 从 Routing 导出两侧各自精确覆盖与源互异。FrontPlan 无 y、h 和后方棋盘参数。
#print axioms Divide.dest
#print axioms Divide.separate
end P2775Temporal
