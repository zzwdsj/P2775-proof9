import CanonicalRoute
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual
variable {T : RootedTree}

def ForkAt (T : RootedTree) (u A : Nat) :=
  ∃ b, T.valid b ∧ Child T.par T.root u b ∧ b ≠ A

-- Destinations before entering u, ending at its parent.
inductive Approach (T : RootedTree) (s : Nat) : List Nat → Nat → Prop where
  | probe : s ≠ T.root → T.par s ≠ T.root → (∀ a, ForkAt T s a) → Approach T s [T.par s] s
  | first {u} : s ≠ T.root → Child T.par T.root s u → Approach T s [] u
  | next {p u a} : Approach T s p u → Child T.par T.root u a →
      ¬ForkAt T u a → Approach T s (p++[u]) a

theorem approach_end {s p u} (h : Approach T s p u) :
    (s::p).getLast? = some (T.par u) ∧ u ≠ T.root := by
  cases h with
  | probe ne _ _ => exact ⟨rfl,ne⟩
  | first _ c => exact ⟨by rw [c.2]; rfl,c.1⟩
  | next _ c _ => exact ⟨by rw [← List.cons_append,List.getLast?_concat,c.2],c.1⟩


def Located (T : RootedTree) (s : Nat) (l : List Nat) :=
  ∃ p u a e k r, Approach T s p u ∧ ForkAt T u a ∧
    Excursion T.par T.root u a e ∧ Park T.par T.root u a k ∧
    Continue T.par T.root u (T.par u) r ∧ l=p++[u]++e++k++[T.par u]++r

theorem locate_rear {w t : World} {o p u a e l}
    (hr : T.valid w.robot) (valid : ValidHoles T.cutTree w.holes)
    (free : w.holes w.robot=true) (goal : t.robot=T.root)
    (app : Approach T w.robot p u)
    (exc : Excursion T.par T.root u a e) (cont : Continue T.par T.root a u l)
    (run : Primitive T.cutTree o (p++[u]++e++l) w t)
    (opt : Opt T w o (p++[u]++e++l)) :
    Located T w.robot (p++[u]++e++l) := by
  induction exc generalizing p l with
  | @leaf u a c =>
    have ne := (approach_end app).2
    obtain ⟨b,edge,diff,np⟩ := pivot_must_fork T run opt goal hr valid free
      (by rw [← List.cons_append,List.getLast?_concat]) (.leaf c) ne
    have hb := cut_edge_to_rooted T edge
    obtain ⟨k,r,pk,co,eq⟩ := continue_nonroot _ _ cont ne
    refine ⟨p,u,a,_,k,r,app,⟨b,hb.2.1,?_,diff⟩,.leaf _ c,pk,co,by simp [eq,List.append_assoc]⟩
    exact hb.2.2.resolve_left (fun h => np h.2.symm)
  | @more u a b m k c inner pk ih =>
    by_cases f : ForkAt T u a
    · obtain ⟨j,r,pj,co,eq⟩ := continue_nonroot _ _ cont (approach_end app).2
      exact ⟨p,u,a,_,j,r,app,f,.more _ _ _ _ c inner pk,pj,co,by simp [eq,List.append_assoc]⟩
    have next : Continue T.par T.root b a (k++[u]++l) := by
      rw [← c.2] at cont ⊢
      exact .step _ _ _ _ c.1 pk cont
    simp only [List.append_assoc] at run opt ⊢
    simpa only [List.append_assoc] using ih (.next app c f) next
      (by simpa only [List.append_assoc] using run)
      (by simpa only [List.append_assoc] using opt)


theorem locate_canonical {w t : World} {o l}
    (hr : T.valid w.robot) (valid : ValidHoles T.cutTree w.holes)
    (free : w.holes w.robot=true) (goal : t.robot=T.root)
    (run : Primitive T.cutTree o l w t) (opt : Opt T w o l)
    (can : Canonical T.par T.root w.robot l) :
    Straight T.par T.root w.robot l ∨
    (∃ a r, Child T.par T.root w.robot a ∧ Continue T.par T.root a w.robot r ∧
      l=[a,w.robot]++r) ∨ Located T w.robot l := by
  cases can with
  | straight h => exact .inl h
  | @rear u0 e0 l0 ne exc cont =>
    cases exc with
    | leaf a c => exact .inr (.inl ⟨u0,_,c,cont,rfl⟩)
    | more u a e k c inner pk =>
      have co : Continue T.par T.root a u0 (k++[w.robot]++l0) := by
        exact (show Continue T.par T.root a u0 (k++[w.robot]++l0) from
          (by rw [← c.2] at cont ⊢; exact .step _ _ _ _ c.1 pk cont))
      right; right
      simpa only [List.append_assoc,List.nil_append] using
        locate_rear hr valid free goal (.first ne c) inner co
          (by simpa only [List.append_assoc,List.nil_append] using run)
          (by simpa only [List.append_assoc,List.nil_append] using opt)
  | @probe x e l ne np exc cont =>
    have f : ForkAt T w.robot x := by
      apply Classical.byContradiction; intro h
      apply no_probe_one_rear_child T (x:=x) (rest:=e++l)
        (by simpa [List.append_assoc] using run)
        (by simpa [List.append_assoc] using opt) goal hr ne valid free
      exact fun y vy cy => Classical.byContradiction fun d => h ⟨y,vy,cy,d⟩
    obtain ⟨k,r,pk,co,eq⟩ := continue_nonroot _ _ cont ne
    have all : ∀ a, ForkAt T w.robot a := by
      intro a
      by_cases eq : a=x
      · exact eq.symm ▸ f
      have vx : T.valid x := by
        cases exc <;> exact trace_valid_mem run hr x (by simp)
      exact ⟨x,vx,excursion_first _ _ exc,Ne.symm eq⟩
    exact .inr (.inr ⟨_,_,_,_,_,_,.probe ne np all,f,exc,pk,co,by simp [eq,List.append_assoc]⟩)



theorem window_shape {u a e k}
    (exc : Excursion T.par T.root u a e) (pk : Park T.par T.root u a k) :
    ∃ m c, e++k=[a]++m++[u] ∧ (a::m).getLast?=some c ∧
      Child T.par T.root u c ∧ (e=[a,u] ∨ 4 ≤ (e++k).length) := by
  have h : ∃ b, e=[a]++b++[u] ∧ (a::b).getLast?=some a ∧
      (e=[a,u] ∨ 4 ≤ e.length) := by
    cases exc with
    | leaf _ _ => exact ⟨[],rfl,rfl,.inl rfl⟩
    | more _ x0 l j _ inner park =>
      obtain ⟨d,hd,eq⟩ := excursion_even_length _ _ inner
      have last : ∃ b, l++j=b++[a] := by
        cases park with
        | some z _ _ => exact ⟨l++[z],by simp⟩
        | none =>
          cases inner with
          | leaf x _ => exact ⟨[x0],rfl⟩
          | more x y r q _ _ _ => exact ⟨[x0]++r++q,by simp⟩
      obtain ⟨b,hb⟩ := last
      exact ⟨l++j,by simp,by rw [hb,← List.cons_append,List.getLast?_concat],
        .inr (by simp; omega)⟩
  obtain ⟨b,eq,last,len⟩ := h
  cases pk with
  | none => exact ⟨b,a,by simpa using eq,last,excursion_first _ _ exc,by simpa using len⟩
  | some z c _ =>
    exact ⟨b++[u]++[z],z,by simp [eq],by rw [← List.cons_append,List.getLast?_concat],
      c,len.imp_right (by simp; omega)⟩

#print axioms locate_canonical
#print axioms window_shape
end P2775Temporal


