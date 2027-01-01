import ParkNames
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}

namespace NewPark
variable (g : NewPark T y P Q r z j)
include g

theorem outgoing (can : CanSend T y P A b v) :
    T.cutTree.distance (moveSupply z j b).2 v=T.cutTree.distance b.2 v := by
  obtain ⟨f,x⟩ := b
  cases f with
  | false => rfl
  | true =>
    change T.cutTree.distance (trade z j x) v=T.cutTree.distance x v
    simp only [CanSend,if_true] at can
    obtain ⟨src,t,mem,lo,hi⟩ := can
    by_cases e : x=z
    · subst x
      rw [trade,if_pos rfl]
      have later : r<level T y v := by rw [g.proj.1] at lo; omega
      rw [Parking.release_distance (T:=T) (ascent_spine g.valid) (g.fresh.1 _ g.dst).2 later,
        Parking.release_distance (T:=T) (ascent_spine g.valid) (g.old.1 _ g.src).2 later]
    have nj : x≠j := by
      intro eq
      rcases src with a|task
      · have pos : 0<r := (g.old.1 _ g.src).2.positive
        rw [eq,g.proj.2] at a
        omega
      · exact e ((g.forward task).2 eq)
    rw [trade,if_neg e,if_neg nj]

theorem travel_eq (a : Routing T y P A L) (pay : (b,z)∈L) :
    travel T (L.map (moveWire z j)) + T.cutTree.distance b.2 z =
      travel T L + T.cutTree.distance b.2 j := by
  obtain ⟨R,p⟩ := pull_front pay
  have fixed : R.map (spanFee T ∘ moveWire z j) = R.map (spanFee T) := by
    apply List.map_congr_left
    intro e he
    have h := p.mem_iff.mpr (.tail _ he)
    have nz : e.2≠z := fun eq =>
      (List.nodup_cons.mp (a.perm p).unique).1 (List.mem_map.mpr ⟨_,he,eq⟩)
    have nj : e.2≠j := fun eq =>
      nz ((g.forward ((a.cover _).mp (List.mem_map.mpr ⟨_,h,rfl⟩))).2 eq)
    change T.cutTree.distance (moveSupply z j e.1).2 (trade z j e.2) = _
    rw [trade,if_neg nz,if_neg nj]
    exact g.outgoing (a.send _ h)
  have unchanged : (moveSupply z j b).2=b.2 := by
    obtain ⟨flag,x⟩ := b
    cases flag with
    | false => rfl
    | true =>
      have can := a.send _ pay
      simp only [CanSend,if_true] at can
      obtain ⟨_,t,_,lo,hi⟩ := can
      have nz : x≠z := by intro e; rw [e] at lo; omega
      have nj : x≠j := by intro e; rw [e,g.proj.2] at lo; rw [g.proj.1] at hi; omega
      exact show trade z j x=x by rw [trade,if_neg nz,if_neg nj]
  rw [travel_perm T (p.map _),travel_perm T p]
  simp only [travel,List.map_cons,List.sum_cons,List.map_map,fixed]
  have e : spanFee T (moveWire z j (b,z))=T.cutTree.distance b.2 j := by
    change T.cutTree.distance (moveSupply z j b).2 (trade z j z)=_
    rw [unchanged,trade,if_pos rfl]
  rw [e]
  unfold spanFee
  simp only
  omega

theorem park_mem (m : (i,v)∈P) : (i,trade z j v)∈Q := by
  have task : Tasks T y P v := List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  by_cases e : v=z
  · subst v
    have eq : level T y z=i := parking_projection (ascent_spine g.valid) (g.old.1 _ m).2
    rw [trade,if_pos rfl,← eq,g.proj.1]
    exact g.dst
  have nj : v≠j := fun b => e ((g.forward task).2 b)
  rw [trade,if_neg e,if_neg nj]
  apply (g.other _ _ _).mp m
  intro b
  subst i
  have nd : (P.map Prod.fst).Nodup := List.pairwise_map.mpr (g.old.2.imp fun p => Nat.ne_of_lt p)
  exact e (congrArg Prod.snd (same_key nd m g.src rfl))

theorem centered (c : Centered T y h P L) (hi : h≤T.dep y) :
    Centered T y h Q (L.map (moveWire z j)) := by
  intro i lo le
  have nz := (park_off_spine (ascent_spine g.valid) (g.old.1 _ g.src).2 (Nat.le_trans le hi)).symm
  have nj := (park_off_spine (ascent_spine g.valid) (g.fresh.1 _ g.dst).2 (Nat.le_trans le hi)).symm
  have eq : trade z j (ascent T y i)=ascent T y i := by rw [trade,if_neg nz,if_neg nj]
  rcases c i lo le with m|⟨two,q,t,m,p,stop⟩
  · exact .inl (List.mem_map.mpr ⟨_,m,by simp [moveWire,Own,moveSupply,eq]⟩)
  · exact .inr ⟨two,trade z j q,trade z j t,List.mem_map.mpr ⟨_,m,by simp [moveWire,moveSupply,eq]⟩,
      List.mem_map.mpr ⟨_,p,rfl⟩,g.park_mem stop⟩

end NewPark
-- CHECKPOINT NewPark.travel_eq 仅替换唯一入弧费用，所有后续释放费用不变。换名保持 Centered。
#print axioms NewPark.travel_eq
#print axioms NewPark.centered
end P2775Temporal
