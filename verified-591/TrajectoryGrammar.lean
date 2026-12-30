import Std
namespace P2775Grammar

variable (par : Nat→Nat) (target : Nat)

-- A child is a non-root vertex whose parent is the current vertex.
def Child (p x : Nat) : Prop := x≠target ∧ par x=p

-- Optional single parking at u, excluding the branch just traversed.
inductive Park (u prev : Nat) : List Nat → Prop where
  | none : Park u prev []
  | some (z : Nat) : Child par target u z → z≠prev → Park u prev [z,u]

-- A descending chain and its return, including at most one parking at
-- each strict interior vertex when returning. The pivot has no park.
-- The trace starts by entering child x and ends by returning to u.
inductive Excursion : Nat → Nat → List Nat → Prop where
  | leaf {u : Nat} (x : Nat) : Child par target u x → Excursion u x [x,u]
  | more {u : Nat} (x y : Nat) (l k : List Nat) :
      Child par target u x → Excursion x y l →
      Park par target x y k → Excursion u x ([x]++l++k++[u])

-- Continue upward, optionally parking at each vertex, but never in
-- the child from which the robot has just arrived.
inductive Continue : Nat → Nat → List Nat → Prop where
  | stop (prev : Nat) : Continue prev target []
  | step (prev u : Nat) (k l : List Nat) :
      u≠target → Park par target u prev k →
      Continue u (par u) l → Continue prev u (k++[par u]++l)

-- Upward from an initial pivot: no park before the first upward step.
inductive Straight : Nat → List Nat → Prop where
  | stop : Straight target []
  | step (u : Nat) (l : List Nat) :
      u≠target → Continue par target u (par u) l → Straight u (par u::l)

inductive Canonical : Nat → List Nat → Prop where
  | straight : Straight par target s l → Canonical s l
  | rear : s≠target → Excursion par target s x e →
      Continue par target x s l → Canonical s (e++l)
  | probe : s≠target → par s≠target → Excursion par target s x e →
      Continue par target x s l → Canonical s ([par s,s]++e++l)

-- If the extension is not canonical, the induction only has to
-- eliminate these three concrete geometrical configurations.
-- For OtherChild, probe and park flags are explicit trace components.
-- SameChildProbe is exactly the final exceptional case in proof9 §2.2.
inductive BadExtension (s v : Nat) : List Nat → Prop where
  | triple (l : List Nat) : BadExtension s v ([v,s,v]++l)
  | otherChild (x : Nat) (e k l probe : List Nat) :
      Child par target v x → x≠s →
      (probe=[] ∨ probe=[par v,v]) →
      Excursion par target v x e →
      Park par target v x k →
      Continue par target v (par v) l →
      (e≠[x,v] ∨ k≠[] ∨ probe≠[]) →
      BadExtension s v ([v]++probe++e++k++[par v]++l)
  | sameChildProbe (e k l : List Nat) :
      Excursion par target v s e → Park par target v s k →
      Continue par target v (par v) l →
      BadExtension s v ([v,par v,v]++e++k++[par v]++l)

theorem excursion_first {u x l} (h : Excursion par target u x l) : Child par target u x := by
  cases h with
  | leaf x h => exact h
  | more x y l k h hnext hp => exact h

theorem excursion_even_length {u x l} (h : Excursion par target u x l) :
    ∃ d, 1≤d ∧ l.length=2*d := by
  induction h with
  | leaf x hx => exact ⟨1,by omega,by simp⟩
  | more x y l k h hnext hp ih =>
    rcases ih with ⟨d,hd,hl⟩
    cases hp with
    | none => exact ⟨d+1,by omega,by simp; omega⟩
    | some z hz hne => exact ⟨d+2,by omega,by simp; omega⟩

theorem excursion_length_two {u x l} (h : Excursion par target u x l) :
    l.length=2 ↔ l=[x,u] := by
  constructor
  · intro hlen
    cases h with
    | leaf x hx => rfl
    | more x y l k hx he hp =>
      rcases excursion_even_length par target he with ⟨d,hd,hlen'⟩
      simp at hlen
      omega
  · intro he; rw [he]; simp

theorem continue_nonroot {prev u l} (h : Continue par target prev u l) (hne : u≠target) :
    ∃ k m, Park par target u prev k ∧ Continue par target u (par u) m ∧ l=k++[par u]++m := by
  cases h with
  | stop prev => exact False.elim (hne rfl)
  | step prev u k l ht hp hc => exact ⟨k,l,hp,hc,rfl⟩

-- The structural induction is entirely independent of obstacle
-- configuration and numerical matching, and checks every possible
-- extension of a canonical suffix by one robot edge.
theorem extend_down {s v l} (hs : s≠target)
    (edge : Child par target s v)
    (h : Canonical par target v l) :
    Canonical par target s (v::l) ∨ BadExtension par target s v (v::l) := by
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
    exact .inr (by simpa [List.append_assoc] using
      (BadExtension.triple (par:=par) (target:=target) (s:=s) (v:=v) (_++_)))

theorem extend_up {s v l} (edge : Child par target v s)
    (h : Canonical par target v l) :
    Canonical par target s (v::l) ∨ BadExtension par target s v (v::l) := by
  have hs := edge.1
  have eq := edge.2
  cases h with
  | straight h =>
    cases h with
    | stop =>
      have hc : Continue par target s (par s) [] := by rw [eq]; exact .stop _
      exact .inl (.straight (by simpa [eq] using (Straight.step s [] hs hc)))
    | step u m ht hc =>
      have c := Continue.step (par:=par) (target:=target) s v [] m ht .none hc
      exact .inl (.straight (by simpa [eq] using (Straight.step (par:=par) (target:=target) s _ hs (by simpa [eq] using c))))
  | rear hv he hc =>
    rcases continue_nonroot par target hc hv with ⟨k,m,hk,hm,rfl⟩
    rename_i x e
    by_cases hx : x=s
    · subst x
      cases he with
      | leaf x hx =>
        exact .inr (by simpa [List.append_assoc] using
          (BadExtension.triple (par:=par) (target:=target) (s:=s) (v:=v) (k++[par v]++m)))
      | more x y el kl hx he hp =>
        have c₁ := Continue.step (par:=par) (target:=target) s v k m hv hk hm
        have c₂ := Continue.step (par:=par) (target:=target) y s kl _ hs hp (by simpa [eq] using c₁)
        exact .inl (by simpa [eq,List.append_assoc] using Canonical.probe hs (by simpa [eq] using hv) he c₂)
    · by_cases small : e=[x,v] ∧ k=[]
      · rcases small with ⟨rfl,rfl⟩
        have pk := Park.some (par:=par) (target:=target) (u:=v) (prev:=s) x (excursion_first par target he) hx
        have c := Continue.step (par:=par) (target:=target) s v [x,v] m hv pk hm
        exact .inl (.straight (by simpa [eq,List.append_assoc] using (Straight.step (par:=par) (target:=target) s _ hs (by simpa [eq] using c))))
      · have bad : e≠[x,v] ∨ k≠[] ∨ ([]:List Nat)≠[] := by
          by_cases e₁ : e=[x,v]
          · exact .inr (.inl (fun ek => small ⟨e₁,ek⟩))
          · exact .inl e₁
        exact .inr (by simpa [List.append_assoc] using (BadExtension.otherChild
          (par:=par) (target:=target) (s:=s) (v:=v) x e k m [] (excursion_first par target he) hx (.inl rfl) he hk hm bad))
  | probe hv hq he hc =>
    rcases continue_nonroot par target hc hv with ⟨k,m,hk,hm,rfl⟩
    rename_i x e
    by_cases hx : x=s
    · subst x
      exact .inr (by simpa [List.append_assoc] using (BadExtension.sameChildProbe
        (par:=par) (target:=target) (s:=s) (v:=v) e k m he hk hm))
    · exact .inr (by simpa [List.append_assoc] using (BadExtension.otherChild
        (par:=par) (target:=target) (s:=s) (v:=v) x e k m [par v,v]
        (excursion_first par target he) hx (.inr rfl) he hk hm (.inr (.inr (by simp)))))

#print axioms extend_down
#print axioms extend_up
end P2775Grammar

namespace P2775Grammar

-- The numeric loop budget in the other-child case. Without a probe
-- the entrance straight segment contains x; without a final park the
-- exit straight segment contains x. A missing hole can therefore cost
-- 2 only when the corresponding extra two-step visit is present.
theorem other_child_budget {par : Nat→Nat} {target v x : Nat}
    {e k probe : List Nat} (he : Excursion par target v x e)
    (hk : Park par target v x k) (hp : probe=[] ∨ probe=[par v,v])
    (nontrivial : e≠[x,v] ∨ k≠[] ∨ probe≠[])
    (entryMissing exitMissing : Nat)
    (en : entryMissing≤2) (ex : exitMissing≤2)
    (en0 : probe=[] → entryMissing=0) (ex0 : k=[] → exitMissing=0) :
    2<probe.length+e.length+k.length ∧
      2+entryMissing+exitMissing≤probe.length+e.length+k.length := by
  rcases excursion_even_length par target he with ⟨d,hd,helen⟩
  have pbound : entryMissing≤probe.length := by
    rcases hp with h|h
    · rw [h]; simp [en0 h]
    · rw [h]; simpa using en
  have kbound : exitMissing≤k.length := by
    cases hk with
    | none => simp [ex0 rfl]
    | some z hz hne => simpa using ex
  have strict : 2<probe.length+e.length+k.length := by
    rcases nontrivial with he'|hk'|hp'
    · have hn : e.length≠2 := fun h => he' ((excursion_length_two par target he).mp h)
      omega
    · cases k with
      | nil => contradiction
      | cons y ys => simp at *; omega
    · cases probe with
      | nil => contradiction
      | cons y ys => simp at *; omega
  exact ⟨strict,by omega⟩

-- If the child is the original start and a probe took place, at least
-- two round trips occur. At length four there can be no final park.
theorem same_child_probe_budget {par : Nat→Nat} {target v s : Nat}
    {e k : List Nat} (he : Excursion par target v s e)
    (hk : Park par target v s k) :
    (e=[s,v] ∧ k=[]) ∨ 6≤2+e.length+k.length := by
  rcases excursion_even_length par target he with ⟨d,hd,helen⟩
  by_cases h : e=[s,v] ∧ k=[]
  · exact .inl h
  · apply Or.inr
    by_cases hd' : d=1
    · have eq := (excursion_length_two par target he).mp (by omega)
      have hk' : k≠[] := fun h' => h ⟨eq,h'⟩
      cases hk with
      | none => contradiction
      | some z hz hne => simp; omega
    · omega

#print axioms other_child_budget
#print axioms same_child_probe_budget
end P2775Grammar
