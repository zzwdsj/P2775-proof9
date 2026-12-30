import ForkExclusion
namespace P2775Concrete
open P2775Tree P2775Staged P2775Trace P2775Global P2775Grammar

theorem excursion_start {par : Nat→Nat} {target u x l}
    (h : Excursion par target u x l) : ∃ tail, l=x::tail := by
  cases h <;> exact ⟨_,rfl⟩

theorem excursion_finish {par : Nat→Nat} {target u x l}
    (h : Excursion par target u x l) : ∃ pre, l=pre++[x,u] := by
  induction h with
  | leaf x hx => exact ⟨[],rfl⟩
  | @more u x y l k hx he hp ih =>
    rcases ih with ⟨p,hp'⟩
    cases hp with
    | none =>
      exact ⟨[x]++p++[y],by simp [hp',List.append_assoc]⟩
    | some z hz hne =>
      exact ⟨[x]++l++[z],by simp [List.append_assoc]⟩

theorem excursion_form {par : Nat→Nat} {target u x l}
    (h : Excursion par target u x l) :
    l=[x,u] ∨ ∃ mid, l=[x]++mid++[x,u] := by
  cases h with
  | leaf x hx => exact .inl rfl
  | @more u x y l k hx he hp =>
    rcases excursion_finish he with ⟨p,hp'⟩
    cases hp with
    | none => exact .inr ⟨p++[y],by simp [hp',List.append_assoc]⟩
    | some z hz hne => exact .inr ⟨l++[z],by simp [List.append_assoc]⟩

-- Pure grammar converts the other-child pattern into the window
-- of regular_window_exclusion, retaining precisely the two potential
-- surcharges. It also records the visited side root x.
theorem other_window_shape {par : Nat→Nat} {target v x}
    {e k probe : List Nat}
    (he : Excursion par target v x e) (hk : Park par target v x k)
    (hp : probe=[] ∨ probe=[par v,v])
    (nontrivial : e≠[x,v] ∨ k≠[] ∨ probe≠[]) :
    ∃ A B m, [v]++probe++e++k++[par v]=[v,A]++m++[v,par v] ∧
      (A=x ∨ A=par v) ∧ Child par target v B ∧
      (A::m).getLast?=some B ∧ x∈A::m ∧
      0<m.length ∧ ((if A=x then 0 else 2)+(if B=x then 0 else 2))≤m.length := by
  have hx := excursion_first par target he
  have hchildlen := excursion_even_length par target he
  rcases hchildlen with ⟨d,hd,hlen⟩
  rcases hp with rfl|rfl
  · cases hk with
    | none =>
      rcases excursion_form he with heq|⟨u,heq⟩
      · exact False.elim (by simpa [heq] using nontrivial)
      · refine ⟨x,x,u++[x],?_,.inl rfl,hx,?_,?_,?_,?_⟩
        · simp [heq,List.append_assoc]
        · simp [List.getLast?_cons,List.getLast?_append]
        · simp
        · simp
        · simp
    | some z hz hne =>
      rcases excursion_start he with ⟨u,heq⟩
      refine ⟨x,z,u++[z],?_,.inl rfl,hz,?_,?_,?_,?_⟩
      · simp [heq,List.append_assoc]
      · simp [List.getLast?_cons,List.getLast?_append]
      · simp
      · simp
      · simp [hne]
        simp [heq] at hlen
        omega
  · cases hk with
    | none =>
      rcases excursion_finish he with ⟨u,heq⟩
      refine ⟨par v,x,[v]++u++[x],?_,.inr rfl,hx,?_,?_,?_,?_⟩
      · simp [heq,List.append_assoc]
      · simp [List.getLast?_cons,List.getLast?_append]
      · simp
      · simp
      · simp
        split <;> omega
    | some z hz hne =>
      refine ⟨par v,z,[v]++e++[z],?_,.inr rfl,hz,?_,?_,?_,?_⟩
      · simp [List.append_assoc]
      · simp [List.getLast?_cons,List.getLast?_append]
      · have hmem : x∈e := (excursion_start he).elim (fun u hh=>by simp [hh])
        simp [hmem]
      · simp
      · simp [hne]
        split <;> omega

#print axioms other_window_shape

-- A finite optimal plan stops the first time its robot reaches target.
theorem opt_no_first_target {T : RootedTree} {w t o v l}
    (old : Primitive T.cutTree o (v::l) w t) (opt : Opt T w o (v::l))
    (hne : l≠[]) : v≠T.root := by
  intro h
  rcases trace_first old with ⟨edge,q,i,j,hs,hq,hp,ht⟩
  have goal : q.robot=T.root := hq.trans h
  have cmp := opt q i [v] goal hp
  have hlen : 0<l.length := by
    cases l with
    | nil => contradiction
    | cons y ys => simp
  simp at cmp
  omega

-- Direction-explicit obligations. Earlier generic exclusions were
-- stronger than necessary: a different-child excursion followed from
-- a DOWNWARD initial edge can be canonical. Only an UPWARD initial
-- edge creates the two bad cases in proof9.
def ExcludeOtherUp (T : RootedTree) : Prop :=
  ∀ (w t : World) (o v x : Nat) (e k l probe : List Nat),
    T.valid w.robot → ValidHoles T.cutTree w.holes → w.holes w.robot=true →
    t.robot=T.root → Child T.par T.root v w.robot →
    Child T.par T.root v x → x≠w.robot →
    (probe=[] ∨ probe=[T.par v,v]) →
    Excursion T.par T.root v x e → Park T.par T.root v x k →
    Continue T.par T.root v (T.par v) l →
    (e≠[x,v] ∨ k≠[] ∨ probe≠[]) →
    Primitive T.cutTree o ([v]++probe++e++k++[T.par v]++l) w t →
    Opt T w o ([v]++probe++e++k++[T.par v]++l) → False

theorem trace_valid_mem {T : CutTree} {o l w t} (h : Primitive T o l w t)
    (hw : T.valid w.robot) : ∀ x∈w.robot::l, T.valid x :=
  P2775Tree.Walk.valid_vertices (trace_walk h) hw

theorem child_edge (T : RootedTree) {v x} (hv : T.valid v) (hx : T.valid x)
    (child : Child T.par T.root v x) : T.cutTree.edge v x :=
  rooted_edge_to_cut T ⟨hv,hx,.inr child⟩

theorem child_not_parent (T : RootedTree) {v x} (hv : T.valid v) (hx : T.valid x)
    (hnv : v≠T.root) (child : Child T.par T.root v x) : x≠T.par v := by
  have h1 := T.depth_step v hv hnv
  have h2 := T.depth_step x hx child.1
  rw [child.2] at h2
  intro he; rw [he] at h2; omega

theorem exclude_other_up (T : RootedTree) : ExcludeOtherUp T := by
  intro w t o v x e k l probe hw hholes hfree goal hsw hx hxs hp he hk hc hn old opt
  rcases w with ⟨s,h⟩
  have hv : T.valid v := trace_valid_mem old hw v (by simp)
  have hnv : v≠T.root := by
    have h' : Primitive T.cutTree o (v::(probe++e++k++[T.par v]++l)) ⟨s,h⟩ t := by simpa [List.append_assoc] using old
    have opt' : Opt T ⟨s,h⟩ o (v::(probe++e++k++[T.par v]++l)) := by simpa [List.append_assoc] using opt
    exact opt_no_first_target h' opt' (by
      intro eq; have hh := congrArg List.length eq
      simp at hh)
  rcases other_window_shape he hk hp hn with ⟨A,B,m,sh,hA,hB,hlast,hzmid,hshort,hbudget⟩
  have shape : [v]++probe++e++k++[T.par v]++l=[v,A]++m++[v,T.par v]++l :=
    congrArg (·++l) sh
  rw [shape] at old opt
  have all := trace_valid_mem old hw
  have hq : T.valid (T.par v) := T.parent_mem v hv hnv
  have hAvalid : T.valid A := all A (by simp)
  have hxvalid : T.valid x := by
    rcases List.mem_cons.mp hzmid with h|h
    · exact h.symm ▸ hAvalid
    · exact all x (by simp [h])
  have hBmem : B∈A::m := by
    rcases List.getLast?_eq_some_iff.mp hlast with ⟨u,hu⟩
    rw [hu]; simp
  have hBvalid : T.valid B := by
    rcases List.mem_cons.mp hBmem with h|h
    · exact h.symm ▸ hAvalid
    · exact all B (by simp [h])
  have eS := child_edge T hv hw hsw
  have eX := child_edge T hv hxvalid hx
  have eB := child_edge T hv hBvalid hB
  have eQ := CutTree.edge_symm (child_edge T hq hv ⟨hnv,rfl⟩)
  have eA : T.cutTree.edge v A := by rcases hA with rfl|rfl; exact eX; exact eQ
  have hsq := child_not_parent T hv hw hnv hsw
  have hxq := child_not_parent T hv hxvalid hnv hx
  have hBq := child_not_parent T hv hBvalid hnv hB
  have hsA : s≠A := by rcases hA with rfl|rfl; exact Ne.symm hxs; exact hsq
  exact regular_window_exclusion T old opt goal hholes hfree eS eA eB eQ eX
    hsq (Ne.symm hxs) hxq hsA hBq hlast hzmid hshort hbudget

#print axioms exclude_other_up
end P2775Concrete
