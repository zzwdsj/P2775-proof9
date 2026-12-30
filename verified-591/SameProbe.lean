import CriticalProbe
namespace P2775Concrete
open P2775Tree P2775Staged P2775Trace P2775Global P2775Grammar

-- The original start's excursion has either a direct return, or a
-- longer return ending at s before the final edge s->v.
theorem same_excursion_shape {par : Nat→Nat} {target v s e}
    (he : Excursion par target v s e) :
    ∃ extra, e=[s]++extra++[v] ∧ (s::extra).getLast?=some s := by
  rcases excursion_form he with h|⟨u,h⟩
  · exact ⟨[],by simpa using h,by simp⟩
  · refine ⟨u++[s],?_,?_⟩
    · simp [h,List.append_assoc]
    · simp [List.getLast?_cons,List.getLast?_append]

theorem exclude_same_child_probe (T : RootedTree) : ExcludeSamePrimitive T := by
  intro w t o v e k l hw hholes hfree goal he hk hc old opt
  rcases w with ⟨s,h⟩
  have hsChild := excursion_first T.par T.root he
  have hv : T.valid v := trace_valid_mem old hw v (by simp)
  have hnv : v≠T.root := by
    have h' : Primitive T.cutTree o (v::([T.par v,v]++e++k++[T.par v]++l)) ⟨s,h⟩ t := by
      simpa [List.append_assoc] using old
    have opt' : Opt T ⟨s,h⟩ o (v::([T.par v,v]++e++k++[T.par v]++l)) := by
      simpa [List.append_assoc] using opt
    exact opt_no_first_target h' opt' (by simp)
  let q := T.par v
  have hq : T.valid q := T.parent_mem v hv hnv
  have eq : T.cutTree.edge v q := CutTree.edge_symm (child_edge T hq hv ⟨hnv,rfl⟩)
  have es : T.cutTree.edge v s := child_edge T hv hw hsChild
  have hsq : s≠q := child_not_parent T hv hw hnv hsChild
  cases hk with
  | some z hz hne =>
    have shape : [v,T.par v,v]++e++[z,v]++[T.par v]++l=
        [v,q]++([v]++e++[z])++[v,q]++l := by simp [q,List.append_assoc]
    rw [shape] at old opt
    have hzvalid : T.valid z := trace_valid_mem old hw z (by simp)
    have ez := child_edge T hv hzvalid hz
    have hzq := child_not_parent T hv hzvalid hnv hz
    have hbudget : ((if q=z then 0 else 2)+(if z=z then 0 else 2))≤([v]++e++[z]).length := by
      simp; split <;> omega
    exact regular_window_exclusion T old opt goal hholes hfree es eq ez eq ez
      hsq (Ne.symm hne) hzq hsq hzq
      (by simp [List.getLast?_cons,List.getLast?_append])
      (by simp) (by simp) hbudget
  | none =>
    rcases same_excursion_shape he with ⟨extra,hShape,lastS⟩
    have shape : [v,T.par v,v]++e++[]++[T.par v]++l =
        [v,q,v,s]++(extra++[v,q]++l) := by simp [hShape,q,List.append_assoc]
    rw [shape] at old opt
    rcases extract_roundtrip old hw hholes hfree hsq with ⟨R⟩
    rcases stationary_or_witness R.stationary (SideBan T v s q) with
      blocked|⟨z,mid,i,j,hz,hole,sum,stat1,stat2⟩
    · exact exclude_blocked_roundtrip T R opt goal hv hnv es eq hholes blocked
    · rcases window_from_roundtrip R hw hsq lastS stat1 stat2 sum hole with ⟨W⟩
      have shape2 : [v,q,v,s]++(extra++[v,q]++l)=[v,q]++([v,s]++extra)++[v,q]++l := by
        simp [List.append_assoc]
      rw [shape2] at opt
      have outside : ∀ x∈q::l, Branch T.safeCuts v q x := by
        have validL : ∀ x∈q::l, T.valid x := by
          intro x hx
          exact trace_valid_mem old hw x (by simp at hx ⊢; rcases hx with rfl|h; simp; simp [h])
        have notV := continue_leaves_subtree T hv hc (T.anc_self v) hnv rfl validL
        intro y hy
        have hn := notV y hy
        apply (opposite_branch eq.2.2 y).1
        change ¬Branch T.safeCuts q v y
        change ¬Branch T.safeCuts (T.par v) v y
        rw [child_branch T hv hnv (validL y hy)]
        exact hn
      exact critical_exclusion_of_window T W opt goal hholes es eq hz.1 hnv rfl
        hsq (Ne.symm hz.2.1) hz.2.2 outside (by simp)

#print axioms exclude_same_child_probe

-- A DOWNWARD prefix either remains canonical, or it literally begins
-- a triple crossing. Unlike the former broad BadExtension type,
-- this statement cannot accidentally treat a canonical side park
-- reached from above as an upward-return obstruction.
theorem extend_down_only_triple {par : Nat→Nat} {target s v l}
    (hs : s≠target) (edge : Child par target s v) (h : Canonical par target v l) :
    Canonical par target s (v::l) ∨ ∃ rest, v::l=[v,s,v]++rest := by
  have hv := edge.1
  have eq := edge.2
  cases h with
  | straight h =>
    cases h with
    | stop => exact False.elim (hv rfl)
    | step u m ht hc =>
      rw [eq] at hc ⊢
      exact .inl (.rear hs (.leaf v edge) hc)
  | @rear x e t hv' he hc =>
    rcases continue_nonroot par target hc hv with ⟨k,m,hk,hm,rfl⟩
    rw [eq] at hm ⊢
    have ex := Excursion.more (par:=par) (target:=target) v x e k edge he hk
    exact .inl (by simpa [List.append_assoc] using Canonical.rear hs ex hm)
  | probe ht hp he hc =>
    rw [eq]
    exact .inr ⟨_,rfl⟩

-- Complete unconditional trajectory normalization for a genuine
-- elementary optimum on an ordinary finite rooted tree. The two
-- exclusions are now THEOREMS, not abstract premises.
theorem canonical_trajectory (T : RootedTree)
    {o l w t} (old : Primitive T.cutTree o l w t)
    (hr : T.valid w.robot) (hv : ValidHoles T.cutTree w.holes) (free : w.holes w.robot=true)
    (goal : t.robot=T.root) (opt : Opt T w o l) :
    Canonical T.par T.root w.robot l := by
  induction l generalizing o w t with
  | nil =>
    have h := (trace_walk old).end_mem
    have eq : t.robot=w.robot := by simpa using h
    rw [←eq,goal]
    exact .straight .stop
  | cons v l ih =>
    have hs : w.robot≠T.root := by
      intro ht
      have hh := opt w 0 [] ht (.nil _)
      simp at hh
    rcases trace_first old with ⟨edge,q,i,j,hsum,hq,hpre,hpost⟩
    have opt' : Optimal T.cutTree.distance (fun _ x y=>T.cutTree.edge x y) T.cutTree.edge w t.robot (i+j) ([v]++l) := by
      simpa [hsum,goal,Opt] using opt
    have suf := optimal_suffix hpre hpost opt'
    have suf' : Opt T q j l := by simpa [goal,Opt] using suf
    rcases primitive_valid_final hpre hr hv with ⟨hqvalid,hqholes⟩
    have hqfree := P2775BridgeTrace.end_free hpre free
    have can := ih hpost hqvalid hqholes hqfree goal suf'
    rw [hq] at can
    have actual := cut_edge_to_rooted T edge
    rcases actual.2.2 with hup|hdown
    · rcases extend_up T.par T.root hup can with yes|bad
      · exact yes
      · exfalso
        generalize he : v::l=trace at old opt bad
        cases bad with
        | triple rest =>
          cases w with
          | mk a h => exact primitive_no_initial_triple T old hr hv (by simpa [Opt,goal] using opt)
        | otherChild x e k l probe hx hne hp hex hk hc hn =>
          exact exclude_other_up T w t o v x e k l probe hr hv free goal hup hx hne hp hex hk hc hn old opt
        | sameChildProbe e k l hx hk hc =>
          exact exclude_same_child_probe T w t o v e k l hr hv free goal hx hk hc old opt
    · rcases extend_down_only_triple hs hdown can with yes|⟨rest,eq⟩
      · exact yes
      · exfalso
        rw [eq] at old opt
        cases w with
        | mk a h => exact primitive_no_initial_triple T old hr hv (by simpa [Opt,goal] using opt)

#print axioms extend_down_only_triple
#print axioms canonical_trajectory
end P2775Concrete
