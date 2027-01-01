import TurnPrefix
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

def turnBoard (T : RootedTree) (u y : Nat) (B H : Holes) : Holes :=
  fun x => if limb T u y x then H x else B x

theorem Axis.turn_price (ax : Axis T y u 1) (pk : Good T y P)
    (allY : ∀ e∈L, limb T u y e.1.2=true)
    (tasks : ∀ v∈L.map Prod.snd, Tasks T y P v) :
    travel T L=weight (T.cutTree.distance u) (origins L) +
      weight (T.cutTree.distance u) (L.map Prod.snd) := by
  apply batch_price
  intro e m
  exact ax.y_distance (allY _ m) (task_vertex_positive (ascent_spine ax.vy) pk
    (tasks _ (List.mem_map.mpr ⟨_,m,rfl⟩)))

theorem Routing.turn {g : Nat} (route : Routing T y P B M) (pk : Good T y P)
    (del : Delta A B p) (va : ValidHoles T.cutTree A)
    (vb : ValidHoles T.cutTree B) (ax : Axis T y u 1) (tip : B y=true)
    (ch : ChosenGroups T A H u y (volume T B (limb T u y)) g) :
    ∃ N, Routing T y P (turnBoard T u y B H) N ∧
    (groupChoice T A (interior T u y) y (volume T B (limb T u y)-1)).fee + travel T N ≤
      cost (groupToll T (interior T u y) y) p + travel T M := by
  obtain ⟨L,R,old,part,price⟩ := route.batch (limb T u y) true
  have zero : ∀ e∈L, level T y e.1.2=0 := fun _ m => ax.zero.mp (part.inside _ m).2
  obtain ⟨nd,sub⟩ := part.used old vb (by
    intro e me can
    rw [CanSend,if_pos (part.inside _ me).1] at can
    exact (can.1.resolve_right (fun t => Nat.ne_of_gt
      (task_vertex_positive (ascent_spine ax.vy) pk t) (zero _ me))).1)
  let xs := (yChoice T A u y (volume T B (limb T u y))).take (origins L).length
  obtain ⟨nx,lx,sx,le⟩ := del.turn_prefix va vb ax tip ch nd sub
  have sx' : xs ⊆ points T (turnBoard T u y B H) (limb T u y) := by
    intro x mx
    have a := sx mx
    have hy := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp a).2).2
    simpa [points,turnBoard,hy] using a
  obtain ⟨W,src,dst,org⟩ := match_batch (L:=L) (xs:=xs) true (by simpa [xs,origins] using lx)
  have task : ∀ v∈L.map Prod.snd, Tasks T y P v := fun v m =>
    (old.cover v).mp (by rw [List.map_append]; exact List.mem_append_left _ m)
  have fst := ax.turn_price pk (fun _ m => (part.inside _ m).2) task
  have snd := ax.turn_price (L:=W) pk (by
    intro e me
    exact ((Bool.and_eq_true _ _).mp (List.mem_filter.mp (sx (after_match src e me).2)).2).2)
    (by rw [dst]; exact task)
  refine ⟨W++R,old.refill part nx sx' src dst ?_ ?_,?_⟩
  · intro x hx v mv
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp mv
    have can := old.send _ (List.mem_append_left _ me)
    rw [CanSend,if_pos (part.inside _ me).1] at can
    obtain ⟨free,hy⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp (sx' hx)).2
    rw [CanSend,if_pos rfl]
    simp only [Prod.snd,ax.zero.mp hy]
    rw [zero e me] at can
    exact ⟨.inl ⟨free,by decide⟩,can.2⟩
  · intro e me can
    by_cases hy : limb T u y e.1.2=true
    · have ne : e.1.1≠true := fun t => part.outside _ me ⟨t,hy⟩
      rw [CanSend,if_neg ne,ax.zero.mp hy] at can
      exact False.elim (Nat.lt_irrefl _ can.2)
    · simp only [CanSend,turnBoard,if_neg hy] at can ⊢
      exact can
  · rw [org,dst] at snd
    rw [travel_append]
    dsimp only [xs] at snd
    omega

#print axioms Axis.turn_price
#print axioms Routing.turn

end P2775Temporal
