import CenterNormal
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}

def trade (z j x : Nat) := if x=z then j else if x=j then z else x
theorem trade_back (z j x : Nat) : trade z j (trade z j x)=x := by
  by_cases a : x=z
  · simp [a,trade]
  by_cases b : x=j
  · simp [b,trade,show j≠z by omega]
  simp [trade,a,b]

def moveSupply (z j : Nat) (a : Supply) : Supply :=
  (a.1,if a.1 then trade z j a.2 else a.2)
def moveWire (z j : Nat) (e : Wire) : Wire := (moveSupply z j e.1,trade z j e.2)

theorem move_back (z j : Nat) (a : Supply) :
    moveSupply z j (moveSupply z j a)=a := by
  obtain ⟨b,x⟩ := a
  cases b <;> simp [moveSupply,trade_back]

structure NewPark (T : RootedTree) (y : Nat) (P Q : List ParkEntry) (r z j : Nat) : Prop where
  valid : T.valid y
  old : ValidParks T.cutTree (ascent T y) (T.dep y) 0 P
  fresh : ValidParks T.cutTree (ascent T y) (T.dep y) 0 Q
  src : (r,z)∈P
  dst : (r,j)∈Q
  levels : layers Q=layers P
  other : ∀ a b, a≠r → ((a,b)∈P ↔ (a,b)∈Q)

theorem new_park (vy : T.valid y) (pk : ValidParks T.cutTree (ascent T y) (T.dep y) 0 P)
    (m : (r,z)∈P) (cand : Parking T.cutTree (ascent T y) (T.dep y) r j) :
    ∃ Q, NewPark T y P Q r z j := by
  obtain ⟨U,V,rfl⟩ := List.append_of_mem m
  obtain ⟨q,eq⟩ := replace_parking pk cand
  exact ⟨_,vy,pk,q,m,by simp,eq,by intro a b ne; simp [ne]⟩

namespace NewPark
variable (g : NewPark T y P Q r z j)
include g

theorem sym : NewPark T y Q P r j z :=
  ⟨g.valid,g.fresh,g.old,g.dst,g.src,g.levels.symm,fun a b ne => (g.other a b ne).symm⟩

theorem proj : level T y z=r ∧ level T y j=r :=
  ⟨parking_projection (ascent_spine g.valid) (g.old.1 _ g.src).2,
   parking_projection (ascent_spine g.valid) (g.fresh.1 _ g.dst).2⟩

theorem stable (v : Nat) : level T y (trade z j v)=level T y v := by
  have e := g.proj
  unfold trade
  split
  · subst v; omega
  split
  · subst v; omega
  · rfl

theorem forward (m : Tasks T y P x) :
    Tasks T y Q (trade z j x) ∧ (x=j → x=z) := by
  have sp := ascent_spine g.valid
  rcases List.mem_append.mp m with main|side
  · obtain ⟨i,lo,hi,eq⟩ := mainRange_mem.mp main
    have nz : x≠z := by rw [eq]; exact (park_off_spine sp (g.old.1 _ g.src).2 (by omega)).symm
    have nj : x≠j := by rw [eq]; exact (park_off_spine sp (g.fresh.1 _ g.dst).2 (by omega)).symm
    rw [trade,if_neg nz,if_neg nj]
    exact ⟨List.mem_append_left _ main,fun h => False.elim (nj h)⟩
  obtain ⟨⟨a,b⟩,mem,eq⟩ := List.mem_map.mp side
  change b=x at eq
  subst b
  by_cases e : a=r
  · subst a
    have nd : (P.map Prod.fst).Nodup := List.pairwise_map.mpr (g.old.2.imp fun p => Nat.ne_of_lt p)
    have xz : x=z := congrArg Prod.snd (same_key nd mem g.src rfl)
    rw [xz,trade,if_pos rfl]
    exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨_,g.dst,rfl⟩),fun _ => rfl⟩
  have eq : level T y x=a := parking_projection sp (g.old.1 _ mem).2
  have nz : x≠z := by intro t; rw [t,g.proj.1] at eq; omega
  have nj : x≠j := by intro t; rw [t,g.proj.2] at eq; omega
  rw [trade,if_neg nz,if_neg nj]
  exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨_,(g.other _ _ e).mp mem,rfl⟩),
    fun h => False.elim (nj h)⟩

theorem tasks : Tasks T y Q (trade z j x) ↔ Tasks T y P x := by
  refine ⟨fun a => ?_,fun m => (g.forward m).1⟩
  have b := (g.sym.forward a).1
  have t : ∀ i, trade j z i=trade z j i := by
    intro i
    unfold trade
    split <;> split <;> simp_all
  rwa [t,trade_back] at b

end NewPark
-- CHECKPOINT NewPark.tasks 双向任务换名，trade 是对合，层表不变，排除新点撞到旧任务。
#print axioms NewPark.tasks

theorem NewPark.send (g : NewPark T y P Q r z j) (can : CanSend T y P A b v) :
    CanSend T y Q A (moveSupply z j b) (trade z j v) := by
  obtain ⟨flag,x⟩ := b
  cases flag with
  | false => exact can
  | true =>
    simp only [CanSend,moveSupply,if_true,g.levels,g.stable,g.tasks] at can ⊢
    refine ⟨?_,can.2⟩
    rcases can.1 with init|t
    · have pos : 0<r := (g.old.1 _ g.src).2.positive
      have nz : x≠z := by intro e; rw [e,g.proj.1] at init; omega
      have nj : x≠j := by intro e; rw [e,g.proj.2] at init; omega
      exact .inl ⟨by rw [trade,if_neg nz,if_neg nj]; exact init.1,init.2⟩
    · exact .inr t

theorem NewPark.routing (g : NewPark T y P Q r z j) (a : Routing T y P A L) :
    Routing T y Q A (L.map (moveWire z j)) := by
  constructor
  · rw [List.map_map]
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp a.sources).imp
    intro e f ne eq
    exact ne (by simpa only [Function.comp_apply,moveWire,move_back] using congrArg (moveSupply z j) eq)
  · rw [List.map_map]
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp a.unique).imp
    intro e f ne eq
    exact ne (by simpa only [Function.comp_apply,moveWire,trade_back] using congrArg (trade z j) eq)
  · intro t
    constructor
    · intro m
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
      obtain ⟨e,h,rfl⟩ := List.mem_map.mp he
      exact g.tasks.mpr ((a.cover _).mp (List.mem_map.mpr ⟨e,h,rfl⟩))
    · intro ht
      have old : Tasks T y P (trade z j t) := g.tasks.mp (by rwa [trade_back])
      obtain ⟨e,he,eq⟩ := List.mem_map.mp ((a.cover _).mpr old)
      exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,
        show trade z j e.2=t by rw [eq,trade_back]⟩
  · intro e he
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp he
    exact g.send (a.send e h)

-- CHECKPOINT NewPark.routing 在原棋盘同步替换目标与释放源，保持初始源身份和全部真实时序。
#print axioms NewPark.routing

end P2775Temporal
