import FrontAxis
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}

def Before (T : RootedTree) (y h : Nat) (P : List ParkEntry) (x : Nat) :=
  (∃ i, 0<i ∧ i≤h ∧ x=ascent T y i) ∨ x∈P.map Prod.snd

theorem layer_join :
    i∈layers (joinStops h P Q) ↔ i∈layers P ∨ ∃ j∈layers Q, i=h+j := by
  simp only [layers,joinStops,List.map_append,List.mem_append,List.mem_map,liftStop]
  constructor
  · rintro (m|⟨_,⟨e,m,rfl⟩,rfl⟩)
    · exact .inl m
    · exact .inr ⟨_,⟨e,m,rfl⟩,rfl⟩
  · rintro (m|⟨_,⟨e,m,rfl⟩,rfl⟩)
    · exact .inl m
    · exact .inr ⟨_,⟨e,m,rfl⟩,rfl⟩

structure Divide (T : RootedTree) (y s h : Nat) (P Q : List ParkEntry) : Prop extends
    Axis T y s h where
  rear : Good T y P
  low : ∀ e∈P, e.1≤h
  front : Good T s Q

namespace Divide
variable (d : Divide T y s h P Q)
include d

theorem layer (m : i∈layers P) : i≤h := by
  obtain ⟨e,mm,rfl⟩ := List.mem_map.mp m
  exact d.low e mm

theorem positive (m : j∈layers Q) : 0<j := by
  obtain ⟨e,mm,rfl⟩ := List.mem_map.mp m
  exact (d.front.1 _ mm).1

theorem before (a : Before T y h P v) : 0<level T y v ∧ level T y v≤h := by
  rcases a with ⟨i,lo,hi,rfl⟩|m
  · have e : level T y (ascent T y i)=i := spine_project (ascent_spine d.vy) (Nat.le_trans hi d.bound)
    omega
  · obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
    have eq : level T y e.2=e.1 := parking_projection (ascent_spine d.vy) (d.rear.1 _ me).2
    rw [eq]
    exact ⟨(d.rear.1 _ me).1,d.low _ me⟩

theorem after (a : Tasks T s Q v) : h<level T y v := by
  have pos : 0<level T s v := task_vertex_positive (ascent_spine d.vs) d.front a
  rw [d.proj] at pos
  omega

theorem tasks : Tasks T y (joinStops h P Q) v ↔ Before T y h P v ∨ Tasks T s Q v := by
  have dep := d.dep
  simp only [Tasks,Before,taskVertices,joinStops,List.mem_append,List.map_append,
    List.map_map,Function.comp_def,liftStop,mainRange_mem,Nat.zero_add]
  constructor
  · rintro (⟨i,lo,hi,rfl⟩|a|b)
    · by_cases low : i≤h
      · exact .inl (.inl ⟨i,lo,low,rfl⟩)
      · exact .inr (.inl ⟨i-h,by omega,by omega,by rw [← d.path,show h+(i-h)=i by omega]⟩)
    · exact .inl (.inr a)
    · exact .inr (.inr b)
  · rintro ((⟨i,lo,hi,rfl⟩|a)|(⟨i,lo,hi,rfl⟩|b))
    · exact .inl ⟨i,lo,by omega,rfl⟩
    · exact .inr (.inl a)
    · exact .inl ⟨h+i,by omega,by omega,(d.path i).symm⟩
    · exact .inr (.inr b)

theorem rear_time (lo : level T y v≤h) :
    CanSend T y (joinStops h P Q) A b v ↔ CanSend T y P A b v := by
  unfold CanSend
  split
  · have subset : Tasks T y P b.2 → Tasks T y (joinStops h P Q) b.2 := by
      intro t
      rcases List.mem_append.mp t with a|a
      · exact List.mem_append_left _ a
      · exact d.tasks.mpr (.inl (.inr a))
    constructor
    · rintro ⟨src,t,m,l,r⟩
      have old : t∈layers P :=
        (layer_join.mp m).resolve_right (by rintro ⟨j,_,eq⟩; omega)
      refine ⟨src.imp_right ?_,t,old,l,r⟩
      intro t
      rcases d.tasks.mp t with (⟨i,il,ih,e⟩|p)|front
      · exact List.mem_append_left _ (mainRange_mem.mpr ⟨i,il,by have := d.bound;omega,e⟩)
      · exact List.mem_append_right _ p
      · have := d.after front; omega
    · rintro ⟨src,t,m,l,r⟩
      exact ⟨src.imp_right subset,t,layer_join.mpr (.inl m),l,r⟩
  · rfl
end Divide

-- CHECKPOINT Divide.tasks 精确分开后方任务与从 s 起算的共享前方任务，rear_time 排除后续停车对后方付款的影响。
#print axioms Divide.tasks
#print axioms Divide.rear_time

def RearStock (T : RootedTree) (y h : Nat) (P : List ParkEntry) (A : Holes) (b : Supply) :=
  level T y b.2 ≤ h ∧
  (if b.1 then (A b.2=true ∧ ¬0<level T y b.2) ∨ Before T y h P b.2
   else A b.2=true ∧ 0<level T y b.2)

def Unlocked (T : RootedTree) (y : Nat) (P : List ParkEntry) (b : Supply) :=
  b.1=false ∨ ∃ r∈layers P, level T y b.2<r

def FromFront (T : RootedTree) (s : Nat) (Q : List ParkEntry) (B : Holes) (b : Supply) (v : Nat) :=
  0<level T s b.2 ∧ CanSend T s Q B b v

def Lender (T : RootedTree) (s : Nat) (B : Holes) (b : Supply) :=
  b.1=false ∧ B b.2=true ∧ 0<level T s b.2

namespace Divide
variable (d : Divide T y s h P Q)
include d

theorem send_out (rear : level T y b.2≤h) (front : Tasks T s Q v) :
    CanSend T y (joinStops h P Q) A b v ↔
    RearStock T y h P A b ∧ (Unlocked T y P b ∨ Delayed T s Q v) := by
  have lt := d.after front
  have eq := d.proj v
  obtain ⟨f,x⟩ := b
  change level T y x≤h at rear
  cases f with
  | false => simp [CanSend,RearStock,Unlocked,rear]
  | true =>
    simp only [CanSend,RearStock,Unlocked,if_true,rear,true_and,Bool.true_eq_false,false_or]
    have old : Tasks T y (joinStops h P Q) x ↔ Before T y h P x :=
      d.tasks.trans (or_iff_left (fun a => Nat.not_lt_of_ge rear (d.after a)))
    rw [old]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨t,m,lo,hi⟩
      rcases layer_join.mp m with p|⟨j,mj,rfl⟩
      · exact .inl ⟨t,p,lo⟩
      · exact .inr ⟨j,mj,d.positive mj,by omega⟩
    · rintro (⟨t,m,lo⟩|⟨t,m,lo,hi⟩)
      · exact ⟨t,layer_join.mpr (.inl m),lo,by have := d.layer m; omega⟩
      · exact ⟨h+t,layer_join.mpr (.inr ⟨_,m,rfl⟩),by omega,by omega⟩

theorem send_in (front : h<level T y b.2) (rear : Before T y h P v)
    (eq : ∀ x, 0<level T s x → A x=B x) :
    CanSend T y (joinStops h P Q) A b v ↔ Lender T s B b := by
  have pos : 0<level T s b.2 := by rw [d.proj]; omega
  have lo := d.before rear
  rw [CanSend,Lender,eq _ pos]
  split
  · rename_i f
    exact iff_of_false (by rintro ⟨_,t,_,l,u⟩; omega) (by simp [f])
  · rename_i f
    simp [Bool.eq_false_iff.mpr f,pos,show 0<level T y b.2 by omega]

theorem send_front (front : h<level T y b.2)
    (eq : ∀ x, 0<level T s x → A x=B x) :
    CanSend T y (joinStops h P Q) A b v ↔ FromFront T s Q B b v := by
  have pos : 0<level T s b.2 := by rw [d.proj]; omega
  have py : 0<level T y b.2 := by omega
  have old : Tasks T y (joinStops h P Q) b.2 ↔ Tasks T s Q b.2 :=
    d.tasks.trans (or_iff_right (fun a => Nat.not_lt_of_ge (d.before a).2 front))
  simp only [CanSend,FromFront,eq _ pos,old,py,pos,true_and,not_true_eq_false,and_false,false_or]
  split
  · apply and_congr_right
    intro _
    have ex := d.proj b.2
    have ev := d.proj v
    constructor
    · rintro ⟨t,m,lo,hi⟩
      rcases layer_join.mp m with a|⟨j,mj,rfl⟩
      · have := d.layer a; omega
      · exact ⟨j,mj,by omega,by omega⟩
    · rintro ⟨j,mj,lo,hi⟩
      exact ⟨h+j,layer_join.mpr (.inr ⟨_,mj,rfl⟩),by omega,by omega⟩
  · rfl
end Divide
-- CHECKPOINT send_out、send_in、send_front 逐弧双向分离时序。仅未解锁外送依赖严格中间的前方停车。
#print axioms Divide.send_out
#print axioms Divide.send_in
#print axioms Divide.send_front

end P2775Temporal
