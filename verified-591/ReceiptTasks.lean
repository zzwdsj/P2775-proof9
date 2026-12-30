import ReceiptPark
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}
variable {es : List Receipt} {e : Receipt} {P : List Pulse} {q : Pulse} {Y : List Nat}

-- Concrete witnesses for one scan row. Keep sublists so that flattening
-- preserves uniqueness, even when the loan targets later have duplicates.
structure Parcel where
  park : List ParkEntry
  pulse : Pulse
  initial : List Nat
  pairs : PairList Nat

def tasksAt (T : RootedTree) (s : Nat) (e : Receipt) (B : Parcel) :=
  ascent T s e.layer.idx :: B.park.map Prod.snd

structure Filled (T : RootedTree) (s : Nat) (e : Receipt) (B : Parcel) : Prop where
  good : Good T s B.park
  parkAt : ∀ b∈B.park, b.1=e.layer.idx
  occurs : B.park≠[] ↔ e.pick.stop=1
  key : receiptKey e=pulseKey B.pulse
  levelAt : ∀ x∈tasksAt T s e B, level T s x=e.layer.idx
  split : B.pulse.use++B.initial=tasksAt T s e B
  size : B.initial.length+e.pick.x=1+e.pick.stop
  emits : B.pulse.emit.Sublist (tasksAt T s e B)
  tip : weight (radial T s) B.pulse.emit=(if B.pulse.emit.length=2 then 1 else 0)
  supply : (src B.pairs).Sublist e.supply
  target : (dst B.pairs).Sublist B.initial
  count : B.pairs.length=if e.pick.stop=1 ∧ 0<e.pick.m ∧ e.pick.x<1+e.pick.stop then 1 else 0
  same : ∀ a∈B.pairs, level T s a.1=level T s a.2
  direct : ∀ a∈B.pairs, T.cutTree.distance a.1 a.2+2=radial T s a.1+radial T s a.2

theorem Replay.local_tasks (g : Replay T s A t (rows T s A) es n)
    (vs : T.valid s) (va : ValidHoles T.cutTree A) (mem : e∈es) :
    ∃ B, Filled T s e B := by
  obtain ⟨u,leg,_⟩ := g.member mem
  have h : e.layer∈rows T s A := g.layers ▸ (List.mem_map.mpr ⟨e,mem,rfl⟩ : e.layer∈es.map Receipt.layer)
  obtain ⟨i,lo,hi,eq⟩ := row_mem.mp h
  have upper : e.layer.idx≤T.dep s := by rw [← eq]; exact hi
  have C := center_level vs upper
  let c := ascent T s e.layer.idx
  have hx := leg.use
  have hy := leg.release
  have bit := leg.bit
  by_cases st : e.pick.stop=1
  · obtain ⟨z,hz,D,sub,tgt,num,same,direct⟩ :
        ∃ z, Parking T.cutTree (ascent T s) (T.dep s) e.layer.idx z ∧
        ∃ D : PairList Nat, (src D).Sublist e.supply ∧
          (dst D).Sublist ([c,z].drop e.pick.x) ∧
          D.length=(if e.pick.stop=1 ∧ 0<e.pick.m ∧ e.pick.x<1+e.pick.stop then 1 else 0) ∧
          (∀ b∈D, level T s b.1=level T s b.2) ∧
          (∀ b∈D, T.cutTree.distance b.1 b.2+2=radial T s b.1+radial T s b.2) := by
      by_cases b : 0<e.pick.m ∧ e.pick.x<1+e.pick.stop
      · obtain ⟨x,mx,z,hz,lx,lz,_,d⟩ := g.direct_at vs va mem st b.1
        refine ⟨z,hz,[(x,z)],List.singleton_sublist.mpr mx,List.singleton_sublist.mpr ?_,
          by rw [if_pos ⟨st,b⟩]; rfl,?_,?_⟩
        · rcases (show e.pick.x=0 ∨ e.pick.x=1 by omega) with he|he <;> simp [he]
        · simpa using lx.trans lz.symm
        · simpa using d
      · exact ⟨_,(g.parking vs mem st).choose_spec,[],List.nil_sublist _,List.nil_sublist _,
          by rw [if_neg (fun o => b o.2)]; rfl,by simp,by simp⟩
    have lz : level T s z=e.layer.idx := parking_projection (ascent_spine vs) hz
    have rz : radial T s z=1 := by unfold radial; rw [lz]; exact hz.edge.2.2
    let H := [c,z]
    refine ⟨⟨[(e.layer.idx,z)],⟨e.layer.idx,e.pick.stop,H.take e.pick.x,H.take e.pick.y⟩,
      H.drop e.pick.x,D⟩,⟨⟨by simpa using And.intro hz.positive hz,by simp⟩,
      by simp,by simp [st],?_,?_,List.take_append_drop _ _,?_,List.take_sublist _ _,?_,
      sub,tgt,num,same,direct⟩⟩
    · simp [receiptKey,pulseKey,H,Nat.min_eq_left (show e.pick.x≤2 by omega),
        Nat.min_eq_left (show e.pick.y≤2 by omega)]
    · simp [tasksAt,c,C.1,lz]
    · simp only [H,List.length_drop,List.length_cons,List.length_nil]; omega
    · rcases (show e.pick.y=0 ∨ e.pick.y=1 ∨ e.pick.y=2 by omega) with h|h|h <;>
        simp [H,h,weight,c,C.2,rz]
  · have zero : e.pick.stop=0 := by omega
    let H := [c]
    refine ⟨⟨[],⟨e.layer.idx,e.pick.stop,H.take e.pick.x,H.take e.pick.y⟩,H.drop e.pick.x,[]⟩,
      ⟨⟨by simp,by simp⟩,by simp,by simp [zero],?_,?_,List.take_append_drop _ _,?_,
      List.take_sublist _ _,?_,List.nil_sublist _,List.nil_sublist _,by simp [zero],by simp,by simp⟩⟩
    · simp [receiptKey,pulseKey,H,Nat.min_eq_left (show e.pick.x≤1 by omega),
        Nat.min_eq_left (show e.pick.y≤1 by omega)]
    · simp [tasksAt,C.1]
    · simp only [H,List.length_drop,List.length_cons,List.length_nil]; omega
    · rcases (show e.pick.y=0 ∨ e.pick.y=1 by omega) with h|h <;> simp [H,h,weight,c,C.2]
#print axioms Replay.local_tasks

end Scan
end P2775Temporal
