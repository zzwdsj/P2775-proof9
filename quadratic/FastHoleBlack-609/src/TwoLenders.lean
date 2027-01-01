import CutPrice
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}
variable {R U K I F : List Wire} {D : Holes}

namespace Divide
variable (d : Divide T y s h P Q)
include d

theorem at_most_two (span : h=0 ∨ RearSpan T y s h A) : P.length≤2 := by
  have bound : ∀ e∈P, e.1=1 ∨ e.1=h := by
    intro e m
    have low := d.low e m
    have pos := (d.rear.1 e m).1
    rcases span with eq|sp
    · omega
    by_cases b : e.1=h
    · exact .inr b
    · exact .inl (sp.layers_only d.rear (List.mem_map.mpr ⟨_,m,rfl⟩) (by omega))
  have order := d.rear.2
  cases P with
  | nil => simp
  | cons a l =>
    cases l with
    | nil => simp
    | cons b l =>
      cases l with
      | nil => simp
      | cons c l =>
        have p := (List.pairwise_cons.mp order).1 b (.head _)
        have q := (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1 c (.head _)
        have := bound a (.head _)
        have := bound b (.tail _ (.head _))
        have := bound c (.tail _ (.tail _ (.head _)))
        omega

theorem cap (span : h=0 ∨ RearSpan T y s h A)
    (g : Routing T y (joinStops h P Q) A (laid R U K I F))
    (c : Centered T y h (joinStops h P Q) (laid R U K I F))
    (b : Blocks T y s h P R U K I F) : I.length≤2 := by
  have nd := (dst_blocks R U K I F).nodup_iff.mp g.unique
  have ni := (nodup_append_iff.mp (nodup_append_iff.mp nd).1).2.1
  have cover := ((d.dest b).mp ⟨g.unique,g.cover⟩).1
  have sub : I.map Prod.snd ⊆ P.map Prod.snd := by
    intro v m
    rcases (cover.2 v).mp (List.mem_append_right _ m) with ⟨i,lo,hi,eq⟩|p
    · obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
      have mem : e∈laid R U K I F := List.mem_append_right _ (List.mem_append_left _ me)
      have top := (b.backIn _ me).1
      have proj : level T y (ascent T y i)=i := spine_project (ascent_spine d.vy) (Nat.le_trans hi d.bound)
      rcases c i lo hi with own|⟨_,q,z,rel,_,_⟩
      · have key := same_key g.unique mem own eq
        have sx : e.1.2=ascent T y i := congrArg (fun a : Wire => a.1.2) key
        rw [sx,proj] at top
        omega
      · have key := same_key g.unique mem rel eq
        have can := g.send _ rel
        simp only [CanSend,if_true] at can
        obtain ⟨_,t,_,l,u⟩ := can
        have sx : e.1.2=q := congrArg (fun a : Wire => a.1.2) key
        rw [sx] at top
        omega
    · exact p
  have np := (nodup_append_iff.mp (taskVertices_nodup (ascent_spine d.vy) d.rear)).2.1
  have len := (split_subset ni np sub).length_eq
  rw [List.length_append,List.length_map,List.length_map] at len
  have := d.at_most_two span
  omega

theorem extract (span : h=0 ∨ RearSpan T y s h A)
    (eq : ∀ x, 0<level T s x → A x=B x)
    (route : ExactRoute T.cutTree (ascent T y) (T.dep y) (joinStops h P Q) A n) :
    ∃ a l c p f, c≤2 ∧ RearCost T y s h P A a l c p ∧ FrontCost T s Q B a l c f ∧
      p+(a+l+c)+f≤n := by
  obtain ⟨L,g,center,le⟩ : ∃ L, Routing T y (joinStops h P Q) A L ∧
      Centered T y h (joinStops h P Q) L ∧ travel T L≤n := by
    rcases span with hz|sp
    · obtain ⟨L,g,le⟩ := exact_tagged.mp route
      exact ⟨L,g,by unfold Centered; intros; omega,le⟩
    · exact (sp.exact_centered (d.join d.rear d.low d.front)).mp route
  obtain ⟨R,U,K,I,F,perm,b⟩ := blocks_exist T y s h P L
  have g' := g.perm perm
  have c' : Centered T y h (joinStops h P Q) (laid R U K I F) := by
    intro i lo hi
    rcases center i lo hi with own|⟨two,q,z,m,mz,p⟩
    · exact .inl (perm.mem_iff.mp own)
    exact .inr ⟨two,q,z,perm.mem_iff.mp m,perm.mem_iff.mp mz,p⟩
  obtain ⟨r,f⟩ := d.separate b eq g'
  rw [travel_perm T perm,d.price b] at le
  exact ⟨_,_,_,_,_,d.cap span g' c' b,
    ⟨_,_,_,_,r,List.length_map _,List.length_map _,List.length_map _,rfl⟩,
    ⟨_,_,_,_,f,List.length_map _,List.length_map _,List.length_map _,rfl⟩,le⟩

theorem budget_iff (span : h=0 ∨ RearSpan T y s h A)
    (eq : ∀ x, 0<level T s x → A x=B x) :
    ExactRoute T.cutTree (ascent T y) (T.dep y) (joinStops h P Q) A n ↔
    ∃ a l c p f, c≤2 ∧ RearCost T y s h P A a l c p ∧ FrontCost T s Q B a l c f ∧
      p+(a+l+c)+f≤n := by
  refine ⟨d.extract span eq,?_⟩
  rintro ⟨a,l,c,p,f,_,r,t,le⟩
  obtain ⟨L,g,b⟩ := exact_tagged.mp (d.restore eq r t)
  exact exact_tagged.mpr ⟨L,g,Nat.le_trans b le⟩
end Divide

-- CHECKPOINT Divide.budget_iff 对给定准备棋盘双向等价，cap 由中心规范和真实停车数导出 c≤2，含 h=0。
#print axioms Divide.cap
#print axioms Divide.budget_iff
end P2775Temporal
