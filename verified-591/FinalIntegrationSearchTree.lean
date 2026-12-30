import FinalIntegrationVerifiedExecution
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- The tree is specified by insertion order. A subtree is the stable
-- subsequence on the chosen side of its first key. Partitioning describes
-- the representation, not comparisons executed during a lookup.
abbrev Triple := Bool × List Nat × List Nat
def triple (v : Vectors) : Triple := (v.bit,v.yo,v.yf)
def cmp3 (x y : Triple) := (tupleRead ⟨x.1,x.2.2,x.2.1,[],[]⟩ ⟨y.1,y.2.2,y.2.1,[],[]⟩).1

theorem cmp3_eq (x y : Triple) : cmp3 x y=.eq ↔ x=y :=
  (tuple_read ⟨x.1,x.2.2,x.2.1,[],[]⟩ ⟨y.1,y.2.2,y.2.1,[],[]⟩).1
#print axioms cmp3_eq

variable {α : Type}

def branchOf (key : α → Triple) (i : α) (d : Ordering) (xs : List α) :=
  xs.filter fun q => decide (cmp3 (key q) (key i)=d)

def descend (key : α → Triple) (x : Triple) : Nat → List α → List α × Option α
  | 0,_ | _,[] => ([],none)
  | n+1,i::is =>
    let d := cmp3 x (key i)
    if d=.eq then ([i],some i) else
      let r := descend key x n (branchOf key i d is)
      (i::r.1,r.2)

theorem descent (key : α → Triple) (x : Triple) (n : Nat) (l : List α) (h : l.length≤n) :
    let r := descend key x n l
    r.1.Sublist l ∧ (r.2=none ↔ ∀ i∈l, x≠key i) ∧
      ∀ i, r.2=some i → ∃ p, r.1=p++[i] ∧ x=key i ∧ ∀ k∈p, x≠key k := by
  induction n generalizing l with
  | zero =>
    have : l=[] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this,descend]
  | succ n ih =>
    cases l with
    | nil => simp [descend]
    | cons i is =>
      let d := cmp3 x (key i)
      let rest := branchOf key i d is
      have sub : rest.Sublist is := List.filter_sublist
      by_cases eq : d=.eq
      · have e := (cmp3_eq ..).mp eq
        rw [descend,if_pos eq]
        exact ⟨(List.nil_sublist is).cons₂ i,⟨by simp,fun f => (f i (.head _) e).elim⟩,
          fun k a => by cases a; exact ⟨[],rfl,e,by simp⟩⟩
      · have ne := mt (cmp3_eq x (key i)).mpr eq
        obtain ⟨s,m,t⟩ := ih rest (by have := sub.length_le; simp at h; omega)
        rw [descend,if_neg eq]
        refine ⟨(s.trans sub).cons₂ _,⟨?_,?_⟩,?_⟩
        · intro a k b e
          rcases List.mem_cons.mp b with rfl|b
          · exact ne e
          · apply m.mp a k _ e
            exact List.mem_filter.mpr ⟨b,decide_eq_true (by rw [← e])⟩
        · intro g
          exact m.mpr fun k b => g _ (.tail _ (sub.subset b))
        · intro k a
          obtain ⟨p,w,e,g⟩ := t k a
          refine ⟨i::p,congrArg (List.cons i) w,e,?_⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · exact ne
          · exact g _ hz
#print axioms descent

def indices (j : Job T W) (p : List Event) (z : Seed) :=
  let l := liveNodes p z
  descend (fun i => triple (seedVectors j (l.get i))) (triple (seedVectors j z))
    l.length (List.finRange l.length)

def treeRefs (j : Job T W) : References j := fun p z =>
  let n := 2*((j.adj.kids ((invocation z).center W.robot)).length+1)
  ⟨(indices j p z).1.take n,by rw [List.length_take]; exact Nat.min_le_left _ _⟩


theorem in_range {n : Nat} (i : Fin n) : i∈List.finRange n := by
  have h : i.val<(List.finRange n).length := by simp
  have e : (List.finRange n)[i.val]=i := by rw [List.getElem_finRange]; rfl
  exact e ▸ List.getElem_mem h
#print axioms in_range

theorem live_length (j : Job T W) {p q : List Event} {z : Seed} {b : Bool}
    (cut : traceKeys j a=p++.emplace z b::q) :
    (liveNodes p z).length≤(j.adj.kids ((invocation z).center W.robot)).length := by
  let keep := fun x => decide (invocation x=invocation z)
  have h := (selected_sub p).trans ((List.sublist_append_left p (.emplace z b::q)).filterMap (selected true))
  rw [← cut,show (traceKeys j a).filterMap (selected true)=actualSeeds j a from
    (dispatch_eq j (fun _ => []) [] _).2.1,(invocation_order j).2] at h
  apply Nat.le_trans (h.filter keep).length_le
  have nd := unique_scopes (a:=a) j
  clear h cut
  generalize invocations j a=l at nd ⊢
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨f,t⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.filter_append]
    by_cases e : i=invocation z
    · subst i
      have off : (l.flatMap (ysFor j)).filter keep=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro x m eq
        obtain ⟨k,mk,hk⟩ := List.mem_flatMap.mp m
        exact f (((scope_of hk).symm.trans (of_decide_eq_true eq)) ▸ mk)
      rw [off,List.append_nil]
      apply Nat.le_trans (List.length_filter_le ..)
      simp [ysFor,(original_order ..).2]
    · have off : (ysFor j i).filter keep=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro x m eq
        exact e ((scope_of m).symm.trans (of_decide_eq_true eq))
      rw [off,List.nil_append]
      exact ih t
#print axioms live_length

def SearchResult (j : Job T W) (a : ForwardTables) (p : List Event) (z : Seed) (b : Bool) :=
  let r := indices j p z
  let read := fun i => (tupleRead (seedVectors j z) (seedVectors j ((liveNodes p z).get i))).1
  (treeRefs j p z).val=r.1 ∧
  bindPath j a (treeRefs j) z=operandsAt j p z r.1 ∧
  (r.2=none ↔ b=true) ∧
  (b=true → ∀ i∈r.1, read i≠.eq) ∧
  (b=false → ∃ i l, r.2=some i ∧ r.1=l++[i] ∧ read i=.eq ∧ ∀ k∈l, read k≠.eq)

theorem seen_search_result (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {p q : List Event} {z : Seed} {b : Bool} (cut : traceKeys j a=p++.emplace z b::q) :
    SearchResult j a p z b := by
  let l := liveNodes p z
  let x := seedVectors j z
  let key := fun i => triple (seedVectors j (l.get i))
  let r := indices j p z
  obtain ⟨s,h,g⟩ := descent key (triple x) l.length (List.finRange l.length) (by simp)
  have len : r.1.length≤l.length := by simpa using s.length_le
  have exactPath : (treeRefs j p z).val=r.1 := by
    apply List.take_of_length_le
    have t : l.length≤_ := live_length j cut
    change r.1.length≤_
    omega
  have iff : r.2=none ↔ b=true := by
    rw [insertion_result j cut]
    refine ⟨fun a y m e => ?_,fun a => h.mpr ?_⟩
    · obtain ⟨i,rfl⟩ := List.get_of_mem m
      exact h.mp a i (in_range _) e.symm
    · intro i _ e
      exact a _ (List.get_mem l i) e.symm
  refine ⟨exactPath,(call_bound j u (treeRefs j) cut).1.trans (congrArg _ exactPath),iff,?_,?_⟩
  · intro a i _ e
    exact h.mp (iff.mpr a) i (in_range _) ((tuple_read ..).1.mp e)
  · intro a
    cases e : r.2 with
    | none => simp [a] at iff; exact (iff e).elim
    | some i =>
      obtain ⟨p,f,t,v⟩ := g i e
      exact ⟨i,p,rfl,f,(tuple_read ..).1.mpr t,fun k m eq => v k m ((tuple_read ..).1.mp eq)⟩
#print axioms seen_search_result

end P2775Temporal.Scan.FinalIntegration
