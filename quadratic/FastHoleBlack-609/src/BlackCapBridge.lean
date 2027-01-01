import BlackCap
import AFProbe

namespace BlackCapBridge
open P2775Temporal
open P2775Temporal.Scan
open P2775Temporal.AFBridge

def state (s : P2775Temporal.AFBridge.State) : BlackCap.State := ⟨s.a,s.l,s.b⟩
def choice (r : Layer) (s : P2775Temporal.AFBridge.State) (p : Pick) : BlackCap.Choice :=
  ⟨r.realHole.toNat,p.m,greedy r s p,p.y,decide (p.stop=1)⟩

theorem valid {s : P2775Temporal.AFBridge.State} (h : Valid s) : BlackCap.Well (state s) := h

theorem genuine_park {r s p} (g : LegalAF r s p (greedy r s p)) :
    (choice r s p).park=(p.stop : Int) := by
  have h := g.bit
  by_cases hz : p.stop=1
  · simp [choice,BlackCap.Choice.park,hz]
  · have h0 : p.stop=0 := by omega
    simp [choice,BlackCap.Choice.park,h0]

theorem legal {r s p} (g : LegalAF r s p (greedy r s p))
    (strict : p.stop=1 → 2≤s.l) :
    BlackCap.Legal (state s) (choice r s p) := by
  have hp := genuine_park g
  have hreal : r.realHole.toNat≤1 := by cases r.realHole <;> decide
  have hx := g.nonneg
  have ha := g.available
  have hn := g.use
  have hy := g.release
  unfold BlackCap.Legal
  rw [hp]
  simp only [choice,state]
  refine ⟨by omega,by omega,by omega,hx,ha,hn,by omega,by omega,?_⟩
  intro h
  exact strict (of_decide_eq_true h)

theorem next {r s p} (g : LegalAF r s p (greedy r s p)) :
    (choice r s p).next (state s) =
      state (out r s p (greedy r s p)) := by
  have hp := genuine_park g
  have hd : (choice r s p).debt (state s) = -(balance r s p (greedy r s p)) := by
    unfold BlackCap.Choice.debt
    rw [hp]
    simp only [choice,state,balance]
    omega
  unfold BlackCap.Choice.next
  rw [hd]
  by_cases hz : p.stop=1 <;>
    simp [BlackCap.Choice.unlocked,state,choice,P2775Temporal.AFBridge.out,hz,Int.add_comm]

inductive Trace : P2775Temporal.AFBridge.State → List Layer → List BlackCap.Choice →
    P2775Temporal.AFBridge.State → Prop
  | nil (s : P2775Temporal.AFBridge.State) : Trace s [] [] s
  | cons {s r p rs cs t} (g : LegalAF r s p (greedy r s p))
      (strict : p.stop=1 → 2≤s.l)
      (tail : Trace (out r s p (greedy r s p)) rs cs t) :
    Trace s (r::rs) (choice r s p::cs) t

theorem exact_trace {s rs cs t} (h : Trace s rs cs t) :
    BlackCap.Run (state s) cs (state t) := by
  induction h with
  | nil s => exact .nil _
  | cons g strict tail ih =>
    apply BlackCap.Run.cons (legal g strict)
    rw [next g]
    exact ih

def black : List Layer → Int
  | [] => 0
  | r::rs => 1-(r.realHole.toNat : Int)+black rs

theorem exact_black {s rs cs t} (h : Trace s rs cs t) : BlackCap.black cs=black rs := by
  induction h with
  | nil => rfl
  | cons g st tail ih => simp [BlackCap.black,BlackCap.Choice.black,choice,black,ih]

-- This is the bridge for *any* exact low-lock-restricted AF trace;
-- it deliberately does not assert that the restriction preserves the physical optimum.
theorem actual_prefix {s u t rs ss ps qs}
    (pre : Trace s rs ps u) (post : Trace u ss qs t)
    (hs : Valid s) (ht : Finished t) :
    (state u).k≤2*(black rs+black ss+s.b) ∧
    u.b≤2*(black rs+black ss+s.b) ∧
    BlackCap.parks ps+BlackCap.parks qs≤black rs+black ss+s.b := by
  have p := exact_trace pre
  have q := exact_trace post
  obtain ⟨ha,hl,hb⟩ := ht
  have hzero : state t=BlackCap.zero := by simp [state,BlackCap.zero,ha,hl,hb]
  rw [hzero] at q
  have bc := BlackCap.prefix_cap p q (valid hs)
  rw [exact_black pre,exact_black post] at bc
  exact bc

#print axioms genuine_park
#print axioms legal
#print axioms next
#print axioms exact_trace
#print axioms actual_prefix
end BlackCapBridge

