import Std
namespace P2775Bridge
structure State (A B : Type) where
  a : A
  b : B
  left : Bool

inductive Chain {A : Type} (step : A → A → Prop) : Nat → A → A → Prop where
  | nil (a) : Chain step 0 a a
  | cons {n a b c} : step a b → Chain step n b c → Chain step (n+1) a c

variable {A B : Type}
variable (L : A → A → Prop) (R : B → B → Prop)
variable (freeL : A → Prop) (freeR : B → Prop)

-- Counts obstacle moves and robot crossings separately. Each obstacle
-- slide remains within one component because the robot occupies an
-- endpoint of the bridge. No slide may involve the robot's endpoint.
inductive Plan : Nat → Nat → State A B → State A B → Prop where
  | nil (q) : Plan 0 0 q q
  | moveL {o c a a' b side q} :
      L a a' →
      (side = true → freeL a ∧ freeL a') →
      Plan o c ⟨a',b,side⟩ q →
      Plan (o+1) c ⟨a,b,side⟩ q
  | moveR {o c a b b' side q} :
      R b b' →
      (side = false → freeR b ∧ freeR b') →
      Plan o c ⟨a,b',side⟩ q →
      Plan (o+1) c ⟨a,b,side⟩ q
  | cross {o c a b side q} :
      freeL a → freeR b →
      Plan o c ⟨a,b,!side⟩ q →
      Plan o (c+1) ⟨a,b,side⟩ q

variable {L R freeL freeR}

theorem Plan.append {o₁ c₁ o₂ c₂ : Nat} {p q r : State A B}
    (h : Plan L R freeL freeR o₁ c₁ p q)
    (j : Plan L R freeL freeR o₂ c₂ q r) :
    Plan L R freeL freeR (o₁+o₂) (c₁+c₂) p r := by
  induction h generalizing o₂ c₂ r with
  | nil q => simpa using j
  | @moveL o c a a' b side q step clear tail ih =>
    have hh := Plan.moveL step clear (ih j)
    simpa only [Nat.add_assoc, Nat.add_comm 1 o₂, Nat.add_left_comm] using hh
  | @moveR o c a b b' side q step clear tail ih =>
    have hh := Plan.moveR step clear (ih j)
    simpa only [Nat.add_assoc, Nat.add_comm 1 o₂, Nat.add_left_comm] using hh
  | @cross o c a b side q ha hb tail ih =>
    have hh := Plan.cross ha hb (ih j)
    simpa only [Nat.add_assoc, Nat.add_comm 1 c₂, Nat.add_left_comm] using hh

theorem projection {o c : Nat} {p q : State A B}
    (h : Plan L R freeL freeR o c p q) :
    ∃ i j, i+j=o ∧ Chain L i p.a q.a ∧ Chain R j p.b q.b := by
  induction h with
  | nil q => exact ⟨0,0,rfl,Chain.nil _,Chain.nil _⟩
  | @moveL o c a a' b side q step clear tail ih =>
    rcases ih with ⟨i,j,hs,hl,hr⟩
    exact ⟨i+1,j,by omega,Chain.cons step hl,hr⟩
  | @moveR o c a b b' side q step clear tail ih =>
    rcases ih with ⟨i,j,hs,hl,hr⟩
    exact ⟨i,j+1,by omega,hl,Chain.cons step hr⟩
  | @cross o c a b side q ha hb tail ih =>
    rcases ih with ⟨i,j,hs,hl,hr⟩
    exact ⟨i,j,hs,hl,hr⟩

theorem replayL {n : Nat} {a a' : A} (h : Chain L n a a') (b : B) :
    Plan L R freeL freeR n 0 ⟨a,b,false⟩ ⟨a',b,false⟩ := by
  induction h with
  | nil a => exact Plan.nil _
  | cons step tail ih => exact Plan.moveL step (by simp) ih

theorem replayR {n : Nat} {b b' : B} (h : Chain R n b b') (a : A) :
    Plan L R freeL freeR n 0 ⟨a,b,true⟩ ⟨a,b',true⟩ := by
  induction h with
  | nil b => exact Plan.nil _
  | cons step tail ih => exact Plan.moveR step (by simp) ih

-- From left to right: every robot crossing except one may be removed.
theorem odd_crossings_normalize
    {o c : Nat} {a₀ a₁ : A} {b₀ b₁ : B}
    (h : Plan L R freeL freeR o c ⟨a₀,b₀,true⟩ ⟨a₁,b₁,false⟩)
    (ha : freeL a₀) (hb : freeR b₁) :
    Plan L R freeL freeR o 1 ⟨a₀,b₀,true⟩ ⟨a₁,b₁,false⟩ := by
  rcases projection h with ⟨i,j,hs,hl,hr⟩
  have p := replayR (L:=L) (freeL:=freeL) (freeR:=freeR) hr a₀
  have r := replayL (R:=R) (freeL:=freeL) (freeR:=freeR) hl b₁
  have q : Plan L R freeL freeR 0 1 ⟨a₀,b₁,true⟩ ⟨a₀,b₁,false⟩ :=
    Plan.cross ha hb (Plan.nil _)
  have hh := (p.append q).append r
  have eq : j+0+i=o := by omega
  rw [eq] at hh
  exact hh

-- Split the right-component projected chain at a real robot crossing,
-- where its endpoint was necessarily free.
theorem right_projection_at_cross
    {o c : Nat} {p q : State A B}
    (h : Plan L R freeL freeR o c p q) (hc : 0 < c) :
    ∃ i j k mid, i+j+k=o ∧
      Chain L i p.a q.a ∧ Chain R j p.b mid ∧
      freeR mid ∧ Chain R k mid q.b := by
  induction h with
  | nil q => omega
  | @moveL o c a a' b side q step clear tail ih =>
    rcases ih hc with ⟨i,j,k,mid,hs,hl,hr1,hfree,hr2⟩
    exact ⟨i+1,j,k,mid,by omega,Chain.cons step hl,hr1,hfree,hr2⟩
  | @moveR o c a b b' side q step clear tail ih =>
    rcases ih hc with ⟨i,j,k,mid,hs,hl,hr1,hfree,hr2⟩
    exact ⟨i,j+1,k,mid,by omega,hl,Chain.cons step hr1,hfree,hr2⟩
  | @cross o c a b side q ha hb tail ih =>
    rcases projection tail with ⟨i,k,hs,hl,hr⟩
    exact ⟨i,0,k,b,by omega,hl,Chain.nil _,hb,hr⟩

-- From left back to left: if there are robot crossings, keep TWO.
-- Zero crossings would not be justified: the temporarily vacant left
-- endpoint may have been essential for obstacle motion.
theorem even_crossings_normalize
    {o c : Nat} {a₀ a₁ : A} {b₀ b₁ : B}
    (h : Plan L R freeL freeR o c ⟨a₀,b₀,true⟩ ⟨a₁,b₁,true⟩)
    (hc : 0 < c) (ha₀ : freeL a₀) (ha₁ : freeL a₁) :
    Plan L R freeL freeR o 2 ⟨a₀,b₀,true⟩ ⟨a₁,b₁,true⟩ := by
  rcases right_projection_at_cross h hc with ⟨i,j,k,mid,hs,hl,hr1,hm,hr2⟩
  have p := replayR (L:=L) (freeL:=freeL) (freeR:=freeR) hr1 a₀
  have q : Plan L R freeL freeR 0 1 ⟨a₀,mid,true⟩ ⟨a₀,mid,false⟩ :=
    Plan.cross ha₀ hm (Plan.nil _)
  have r := replayL (R:=R) (freeL:=freeL) (freeR:=freeR) hl mid
  have u : Plan L R freeL freeR 0 1 ⟨a₁,mid,false⟩ ⟨a₁,mid,true⟩ :=
    Plan.cross ha₁ hm (Plan.nil _)
  have v := replayR (L:=L) (freeL:=freeL) (freeR:=freeR) hr2 a₁
  have hh := (((p.append q).append r).append u).append v
  have eq : j+0+i+0+k=o := by omega
  rw [eq] at hh
  exact hh

#print axioms odd_crossings_normalize
#print axioms even_crossings_normalize
end P2775Bridge

