import MatrixBuild
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

-- Concrete destinations paid by releases, and concrete tasks chosen for later reuse.
structure Pulse where
  idx : Nat
  stop : Nat
  use : List Nat
  emit : List Nat

def Ordered (f : Nat → Nat) (P : List Pulse) :=
  P.Pairwise (fun q r => q.idx < r.idx) ∧
  ∀ q∈P, ∀ x∈q.use++q.emit, f x=q.idx

def Gate (P : List Pulse) (i j : Nat) := ∃ q∈P, q.stop=1 ∧ i<q.idx ∧ q.idx<j

structure Flow (f : Nat → Nat) (P : List Pulse) (u k : List Nat) (R : PairList Nat) : Prop where
  sources : (src R).Perm (P.flatMap Pulse.emit)
  tasks : (u++(k++dst R)).Perm (P.flatMap Pulse.use)
  wait : ∀ x∈k, Gate P 0 (f x)
  strict : ∀ e∈R, Gate P (f e.1) (f e.2)

inductive Counts : Nat → Nat → List Pulse → Prop where
  | nil : Counts 0 0 []
  | cons {a l} {q : Pulse} {P} : q.use.length≤a →
      Counts (a-q.use.length + if q.stop=1 then l else 0)
        (q.emit.length + if q.stop=1 then 0 else l) P → Counts a l (q::P)

variable {P : List Pulse} {q : Pulse} {u k : List Nat} {R : PairList Nat} {f : Nat → Nat}
variable {l : Nat}

theorem cancel_block {α : Type} {X Y Z : List α}
    (h : (X++Y).Perm (X++Z)) : Y.Perm Z := by
  induction X with
  | nil => exact h
  | cons x X ih => exact ih (List.Perm.cons_inv h)
#print axioms cancel_block

theorem split_block {α : Type} {X Y U V : List α} (h : (U++V).Perm (X++Y)) (b : α → Bool)
    (hb : ∀ x∈X, b x=true) (hy : ∀ y∈Y, ¬b y=true) (hv : ∀ z∈V, ¬b z=true) :
    ∃ W, U.Perm (X++W) ∧ (W++V).Perm Y := by
  have p := h.filter b
  rw [List.filter_append,List.filter_append,List.filter_eq_self.mpr hb,
    List.filter_eq_nil_iff.mpr hy,List.filter_eq_nil_iff.mpr hv,List.append_nil,List.append_nil] at p
  have m := (filter_partition_perm b U).trans (p.append_right _)
  refine ⟨_,m,cancel_block (X:=X) ?_⟩
  rw [← List.append_assoc]
  exact (m.append_right V).symm.trans h
#print axioms split_block

theorem split_emits {X Y : List Nat} (h : (src R).Perm (X++Y)) (b : Nat → Bool)
    (hb : ∀ x∈X, b x=true) (hy : ∀ y∈Y, ¬b y=true) :
    ∃ D L, R.Perm (D++L) ∧ (src D).Perm X ∧ (src L).Perm Y := by
  have p := h.filter b
  rw [List.filter_append,List.filter_eq_self.mpr hb,List.filter_eq_nil_iff.mpr hy,List.append_nil,
    src,List.filter_map] at p
  have m := filter_partition_perm (b ∘ Prod.fst) R
  refine ⟨_,_,m,p,cancel_block (X:=X) ?_⟩
  have e := (m.map Prod.fst).symm.trans h
  rw [List.map_append] at e
  exact (p.append_right _).symm.trans e
#print axioms split_emits

theorem Ordered.tail (h : Ordered f (q::P)) : Ordered f P :=
  ⟨(List.pairwise_cons.mp h.1).2,fun e m => h.2 e (.tail _ m)⟩
#print axioms Ordered.tail

theorem Ordered.later (h : Ordered f (q::P)) {g : Pulse → List Nat}
    (sub : ∀ a, g a ⊆ a.use++a.emit) (hx : x∈P.flatMap g) : q.idx<f x := by
  obtain ⟨e,m,t⟩ := List.mem_flatMap.mp hx
  rw [h.tail.2 e m x (sub _ t)]
  exact (List.pairwise_cons.mp h.1).1 _ m
#print axioms Ordered.later

theorem Flow.trim (o : Ordered f (q::P)) (h : Flow f (q::P) u k R) :
    q.use.length≤u.length ∧
    ∃ U K L, Flow f P U K L ∧
      U.length=u.length-q.use.length+(if q.stop=1 then k.length else 0) ∧
      K.length=q.emit.length+(if q.stop=1 then 0 else k.length) := by
  have first : ∀ r∈q::P, q.idx≤r.idx := by
    intro r m
    rcases List.mem_cons.mp m with rfl|m
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp o.1).1 _ m)
  have gate : ∀ x y, Gate (q::P) x y → q.idx<y := by
    rintro x y ⟨r,m,_,_,lt⟩
    exact Nat.lt_of_le_of_lt (first _ m) lt
  have later : ∀ e∈R, Gate P (f e.1) (f e.2) := by
    intro e m
    have low : q.idx≤f e.1 := by
      obtain ⟨r,n,hx⟩ := List.mem_flatMap.mp
        (h.sources.mem_iff.mp (List.mem_map.mpr ⟨e,m,rfl⟩))
      rw [o.2 r n _ (List.mem_append_right _ hx)]
      exact first r n
    obtain ⟨r,n,k',lt,hi⟩ := h.strict e m
    rcases List.mem_cons.mp n with rfl|n
    · omega
    · exact ⟨_,n,k',lt,hi⟩
  have srcs := h.sources
  have tasks := h.tasks
  rw [List.flatMap_cons] at srcs tasks
  obtain ⟨D,L,pr,pd,pl⟩ := split_emits srcs (fun x => decide (f x=q.idx))
    (fun x m => decide_eq_true (o.2 q (.head _) x (List.mem_append_right _ m)))
    (fun x m => by
      have := o.later (g:=Pulse.emit) (fun a _ b => List.mem_append_right _ b) m
      simp only [decide_eq_true_eq]; omega)
  obtain ⟨U,pu,pt⟩ := split_block tasks (fun x => decide (f x=q.idx))
    (fun x m => decide_eq_true (o.2 q (.head _) x (List.mem_append_left _ m)))
    (fun x m => by
      have := o.later (g:=Pulse.use) (fun a _ b => List.mem_append_left _ b) m
      simp only [decide_eq_true_eq]; omega)
    (by
      intro x mx
      simp only [decide_eq_true_eq]
      rcases List.mem_append.mp mx with m|m
      · exact Nat.ne_of_gt (gate _ _ (h.wait x m))
      · obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
        exact Nat.ne_of_gt (gate _ _ (h.strict e me)))
  have time : ∀ e∈L, Gate P (f e.1) (f e.2) :=
    fun e m => later e (pr.mem_iff.mpr (List.mem_append_right _ m))
  have newWait : ∀ z∈dst D, Gate P 0 (f z) := by
    intro z m
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
    obtain ⟨r,n,b,lt,hi⟩ := later e (pr.mem_iff.mpr (List.mem_append_left _ me))
    exact ⟨r,n,b,by omega,hi⟩
  have dsts : (dst R).Perm (dst D++dst L) := by
    rw [dst,dst,dst,← List.map_append]; exact pr.map _
  have t := ((dsts.append_left k).append_left U).symm.trans pt
  have lu := pu.length_eq
  rw [List.length_append] at lu
  have ld : (dst D).length=q.emit.length := by simpa [src,dst] using pd.length_eq
  refine ⟨by omega,?_⟩
  by_cases e : q.stop=1
  · exact ⟨U++k,dst D,L,⟨pl,by rw [List.append_assoc]; exact t,newWait,time⟩,
      by rw [List.length_append,if_pos e]; omega,by simp [e,ld]⟩
  · refine ⟨U,k++dst D,L,⟨pl,by rw [List.append_assoc]; exact t,?_,time⟩,
      by rw [if_neg e]; omega,by rw [List.length_append,if_neg e]; omega⟩
    intro z m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨r,n,b,lo,hi⟩ := h.wait z m
      exact ⟨r,(List.mem_cons.mp n).resolve_left (fun eq => e (eq ▸ b)),b,lo,hi⟩
    · exact newWait z m
#print axioms Flow.trim

theorem Flow.counts (o : Ordered f P) (h : Flow f P u k R) : Counts u.length k.length P := by
  induction P generalizing u k R with
  | nil =>
    have e := h.tasks.length_eq
    simp at e
    rw [e.1,e.2.1]
    exact .nil
  | cons q P ih =>
    obtain ⟨l,U,K,L,g,a,b⟩ := h.trim o
    exact .cons l (by rw [← a,← b]; exact ih o.tail g)
#print axioms Flow.counts

end Scan
end P2775Temporal
