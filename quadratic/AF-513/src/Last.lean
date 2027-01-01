import Interpolate
namespace Bridge.RAM

-- cuts[0..R], D = cuts[R]. before iteration u, idx is the old i.
structure Cuts (c : Nat → Nat) (R : Nat) : Prop where
  first : c 0 = 0
  non : 0 < R
  strict : ∀ i, i < R → c i < c (i+1)

def idx (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | u+1 => let i := idx c u
           if c (i+1) = u then i+1 else i

def buildLast (c : Nat → Nat) : Nat → Mem
  | 0 => fun _ => none
  | u+1 => put (buildLast c u) u (c (idx c (u+1)))

variable {c : Nat → Nat} {R : Nat}

theorem bracket (h : Cuts c R) (u : Nat) (bound : u < c R) :
    idx c u + 1 ≤ R ∧ idx c (u+1) < R ∧
      c (idx c (u+1)) ≤ u ∧ u < c (idx c (u+1)+1) := by
  induction u with
  | zero =>
    have e : c 0 < c 1 := h.strict 0 h.non
    have z := h.first
    have g : c 1 ≠ 0 := by omega
    simp [idx,g,z,h.non]
    have := h.non
    omega
  | succ u ih =>
    obtain ⟨_,le,low,up⟩ := ih (by omega)
    have eq : idx c (u+1+1) = if c (idx c (u+1)+1)=u+1 then
      idx c (u+1)+1 else idx c (u+1) := rfl
    rw [eq]
    generalize idx c (u+1) = j at le low up ⊢
    split
    next e =>
      have jr : j+1 < R := by
        by_cases z : j+1=R
        · rw [z] at e; omega
        · omega
      have := h.strict (j+1) jr
      omega
    next => omega

theorem last_read (h : Cuts c R) (n u : Nat) (len : n ≤ c R) (lt : u < n) :
    ∃ i, i < R ∧ c i ≤ u ∧ u < c (i+1) ∧ buildLast c n u = some (c i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : u=n
    · subst u
      obtain ⟨_,b,x,y⟩ := bracket h n (by omega)
      exact ⟨_,b,x,y,by simp [buildLast,put]⟩
    · obtain ⟨i,b,x,y,eq⟩ := ih (by omega) (by omega)
      exact ⟨i,b,x,y,by simp [buildLast,put,e,eq]⟩

theorem last_options (h : Cuts c R) {d : Nat} (pos : 0 < d) (cap : d ≤ c R) :
    ∃ i, i < R ∧ c i < d ∧ d ≤ c (i+1) ∧ buildLast c (c R) (d-1) = some (c i) := by
  obtain ⟨i,b,x,y,eq⟩ := last_read h (c R) (d-1) (by omega) (by omega)
  exact ⟨i,b,by omega,by omega,eq⟩

#print axioms bracket
#print axioms last_read
#print axioms last_options
end Bridge.RAM
