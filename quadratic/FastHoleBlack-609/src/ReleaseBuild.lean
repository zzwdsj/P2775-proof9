import ReleaseFlow
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

variable {P : List Pulse} {q : Pulse} {u k U K : List Nat} {R D : PairList Nat} {f : Nat → Nat}
variable {l : Nat}

theorem Gate.more {q : Pulse} (h : Gate P i j) : Gate (q::P) i j := by
  obtain ⟨r,m,b,lo,hi⟩ := h
  exact ⟨_,.tail _ m,b,lo,hi⟩
#print axioms Gate.more

theorem release_pairs (len : u.length=k.length) : ∃ D : PairList Nat, src D=u ∧ dst D=k := by
  induction u generalizing k with
  | nil =>
    exact ⟨[],rfl,(List.length_eq_zero_iff.mp len.symm).symm⟩
  | cons x u ih =>
    cases k with
    | nil => simp at len
    | cons z k =>
      obtain ⟨D,rfl,rfl⟩ := ih (by simpa using len)
      exact ⟨(x,z)::D,rfl,rfl⟩
#print axioms release_pairs

theorem Flow.prepend (o : Ordered f (q::P)) (pos : 0<q.idx) (srcs : src D=q.emit)
    (h : Flow f P (if q.stop=1 then U++K else U)
      (if q.stop=1 then dst D else K++dst D) R) :
    Flow f (q::P) (q.use++U) K (D++R) := by
  have tasks : (U++(K++(dst D++dst R))).Perm (P.flatMap Pulse.use) := by
    have e := h.tasks
    split at e <;> simp only [List.append_assoc] at e <;> exact e
  have w : ∀ z∈dst D, Gate P 0 (f z) := by
    intro z m
    apply h.wait
    split
    · exact m
    · exact List.mem_append_right _ m
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.flatMap_cons,src,List.map_append,show D.map Prod.fst=q.emit from srcs]
    exact h.sources.append_left _
  · rw [List.flatMap_cons,dst,List.map_append,List.append_assoc]
    exact tasks.append_left _
  · intro z m
    by_cases b : q.stop=1
    · have later := o.later (g:=Pulse.use) (fun a _ e => List.mem_append_left _ e)
        (tasks.mem_iff.mp (List.mem_append_right _ (List.mem_append_left _ m)))
      exact ⟨q,.head _,b,pos,later⟩
    · exact (h.wait z (by rw [if_neg b]; exact List.mem_append_left _ m)).more
  · intro e m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨r,n,b,_,hi⟩ := w e.2 (List.mem_map.mpr ⟨_,m,rfl⟩)
      have l := o.2 q (.head _) e.1
        (List.mem_append_right _ (by rw [← srcs]; exact List.mem_map.mpr ⟨_,m,rfl⟩))
      exact ⟨r,.tail _ n,b,by rw [l]; exact (List.pairwise_cons.mp o.1).1 _ n,hi⟩
    · exact (h.strict e m).more
#print axioms Flow.prepend

theorem split_size (h : u.length=a+l) :
    ∃ X Y : List Nat, u=X++Y ∧ X.length=a ∧ Y.length=l :=
  ⟨u.take a,u.drop a,(List.take_append_drop _ _).symm,
    by rw [List.length_take,h]; omega,by rw [List.length_drop,h]; omega⟩
#print axioms split_size

theorem Counts.realize (o : Ordered f P) (pos : ∀ q∈P, 0<q.idx) (g : Counts a l P) :
    ∃ u k R, u.length=a ∧ k.length=l ∧ Flow f P u k R := by
  induction g with
  | nil => exact ⟨[],[],[],rfl,rfl,⟨.nil,.nil,by simp,by simp⟩⟩
  | @cons a l q P le _ ih =>
    obtain ⟨u,k,R,hu,hk,h⟩ := ih o.tail (fun r m => pos r (.tail _ m))
    have lo := pos q (.head _)
    by_cases e : q.stop=1
    · rw [if_pos e] at hu hk
      obtain ⟨U,K,rfl,s,t⟩ := split_size hu
      obtain ⟨D,sd,dd⟩ := release_pairs (u:=q.emit) (k:=k) (by omega)
      refine ⟨q.use++U,K,D++R,by rw [List.length_append]; omega,t,?_⟩
      apply Flow.prepend o lo sd
      rw [if_pos e,if_pos e,dd]
      exact h
    · rw [if_neg e] at hu hk
      -- The old locked pool stays locked. The remaining targets are for new emissions.
      obtain ⟨K,Z,rfl,s,t⟩ := split_size (a:=l) (l:=q.emit.length) (u:=k) (by omega)
      obtain ⟨D,sd,dd⟩ := release_pairs t.symm
      refine ⟨q.use++u,K,D++R,by rw [List.length_append]; omega,s,?_⟩
      apply Flow.prepend o lo sd
      rw [if_neg e,if_neg e,dd]
      exact h
#print axioms Counts.realize

theorem counts_iff (o : Ordered f P) (pos : ∀ q∈P, 0<q.idx) :
    Counts a l P ↔ ∃ u k R, u.length=a ∧ k.length=l ∧ Flow f P u k R := by
  refine ⟨Counts.realize o pos,?_⟩
  rintro ⟨u,k,R,rfl,rfl,h⟩
  exact h.counts o
#print axioms counts_iff

end Scan
end P2775Temporal
