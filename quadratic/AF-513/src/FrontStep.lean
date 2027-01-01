import RealFront
namespace P2775Temporal
namespace Scan

structure Layer where
  idx : Nat
  realHole : Bool
  side : List Nat
  canStop : Nat
  terminal : Bool

structure Pick where
  give : Nat
  m : Nat
  stop : Nat
  x : Nat
  y : Nat

def dc (r : Layer) (p : Pick) := if r.realHole then p.give else 0
def ds (r : Layer) (p : Pick) := p.give - dc r p
def own (r : Layer) (t : EntryState) (p : Pick) :=
  (if r.realHole=true ∨ (r.idx=1 ∧ t.need=true) then 1 else 0) - dc r p

structure Legal (r : Layer) (t : EntryState) (p : Pick) : Prop where
  debit : p.give ≤ t.need.toNat
  capacity : p.m + ds r p ≤ r.side.length
  parking : p.stop ≤ r.canStop
  bit : p.stop ≤ 1
  last : r.terminal=true → p.stop=0 ∧ p.y=0
  available : p.x ≤ t.a
  use : p.x ≤ 1+p.stop
  release : p.y ≤ 1+p.stop

def out (r : Layer) (t : EntryState) (p : Pick) : EntryState :=
  ⟨t.a-p.x + (if p.stop=1 then t.l else 0),
   p.y + (if p.stop=1 then 0 else t.l),
   t.b + (own r t p : Int) + p.m - 1 - p.stop + p.x,
   t.need && decide (p.give=0)⟩

def cut (t : EntryState) := t.a+t.l+t.b.natAbs
def localFee (r : Layer) (p : Pick) :=
  (r.side.take (p.m+ds r p)).sum + p.give*(r.idx-1) +
  3*p.stop + (if p.y=2 then 1 else 0) -
  (if p.stop=1 ∧ p.m>0 ∧ p.x<1+p.stop then 2 else 0)

def Done (t : EntryState) := t.a=0 ∧ t.l=0 ∧ t.b=0 ∧ t.need=false

inductive Run : EntryState → List Layer → Nat → Prop where
  | nil {t} : Done t → Run t [] 0
  | cons {t r p rs n} : Legal r t p → Run (out r t p) rs n →
      Run t (r::rs) (localFee r p + cut (out r t p) + n)

variable {r : Layer} {p : Pick} {t u : EntryState} {rs : List Layer} {n : Nat}

theorem Legal.balance (g : Legal r t p) :
    (out r t p).a + (out r t p).l + p.x = t.a+t.l+p.y ∧
    (out r t p).need.toNat+p.give=t.need.toNat := by
  have := g.available
  have := g.debit
  simp only [out]
  constructor
  · split <;> omega
  · cases e : t.need <;> rw [e] at this
    · simp at this; simp [this]
    · simp at this
      rcases (show p.give=0 ∨ p.give=1 by omega) with h|h <;> simp [h]
#print axioms Legal.balance

def Better (u t : EntryState) :=
  u.a+u.l=t.a+t.l ∧ u.b=t.b ∧ u.need=t.need ∧ t.a≤u.a

theorem Legal.copy (g : Legal r t p) (b : Better u t) :
    Legal r u p ∧ Better (out r u p) (out r t p) ∧
    cut (out r u p)=cut (out r t p) := by
  obtain ⟨eq,hb,hn,ha⟩ := b
  have hx := g.available
  have gu : Legal r u p :=
    ⟨by rw [hn]; exact g.debit,g.capacity,g.parking,g.bit,g.last,by omega,g.use,g.release⟩
  have sums : (out r u p).a+(out r u p).l=(out r t p).a+(out r t p).l := by
    have := gu.balance.1
    have := g.balance.1
    omega
  have same : (out r u p).b=(out r t p).b := by simp [out,own,hb,hn]
  refine ⟨gu,⟨sums,same,by simp [out,hn],?_⟩,by unfold cut; rw [sums,same]⟩
  simp only [out]
  split <;> omega
#print axioms Legal.copy

theorem Run.copy (g : Run t rs n) (b : Better u t) : Run u rs n := by
  induction g generalizing u with
  | nil h =>
    apply Run.nil
    unfold Done at *
    unfold Better at b
    exact ⟨by omega,by omega,b.2.1.trans h.2.2.1,b.2.2.1.trans h.2.2.2⟩
  | cons h _ ih =>
    obtain ⟨gu,bo,eq⟩ := h.copy b
    rw [← eq]
    exact .cons gu (ih bo)
#print axioms Run.copy

def Mid (t : EntryState) := 2≤t.a ∧ 3≤t.l
def Key (u t : EntryState) := u.a+u.l=t.a+t.l ∧ u.b=t.b ∧ u.need=t.need
def Station (r : Layer) := r.terminal=false ∧ 1≤r.canStop
def upgrade (p : Pick) : Pick := ⟨p.give,p.m,1,p.x+1,p.y+1⟩

theorem upgrade_fee (r : Layer) (h : p.stop=0) :
    localFee r (upgrade p) ≤ localFee r p + 4 := by
  have d : ds r (upgrade p)=ds r p := rfl
  unfold localFee
  rw [d]
  simp [upgrade,h]
  repeat' first | omega | split
#print axioms upgrade_fee

theorem Legal.upgrade (g : Legal r t p) (st : Station r) (h : p.stop=0)
    (key : Key u t) (ha : 2≤u.a) (hl : 1≤t.l) :
    Legal r u (Scan.upgrade p) ∧ Better (out r u (Scan.upgrade p)) (out r t p) ∧
    (out r u (Scan.upgrade p)).l≤2 := by
  obtain ⟨eq,hb,hn⟩ := key
  have hx := g.use
  have hy := g.release
  have av := g.available
  have gu : Legal r u (Scan.upgrade p) := by
    refine ⟨by rw [hn]; exact g.debit,g.capacity,st.2,Nat.le_refl _,?_,?_,?_,?_⟩
    · simp [st.1]
    all_goals simp only [Scan.upgrade]; omega
  refine ⟨gu,⟨?_,?_,?_,?_⟩,?_⟩
  all_goals simp [out,Scan.upgrade,own,dc,h,hb,hn] <;> omega
#print axioms Legal.upgrade
end Scan
end P2775Temporal
