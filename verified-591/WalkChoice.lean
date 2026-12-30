import LateRelease
import FirstGive
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

def takeReal (f : Bool) (r : Layer) (t : EntryState) :=
  (f && t.need && r.realHole).toNat

def sweep (f : Bool) (t : EntryState) : List Layer → EntryState × Nat
  | [] => (t,0)
  | r::cs =>
    let d := takeReal f r t
    let v := walkNext r t d
    let q := sweep f v cs
    (q.1,d*(r.idx-1)+cut v+q.2)

theorem sweep_walk (f : Bool) (t : EntryState) (plain : ∀ r∈cs, Plain r) :
    Walk t cs (sweep f t cs).1 (sweep f t cs).2 := by
  induction cs generalizing t with
  | nil => exact Walk.nil
  | cons r cs ih =>
    rw [sweep]
    exact Walk.cons (plain _ (.head _))
      (by cases e : t.need <;> simp [takeReal,e] <;> cases f <;> cases r.realHole <;> decide)
      (by intro e; simp [takeReal,e]) (ih _ fun r h => plain r (.tail _ h))
#print axioms sweep_walk

theorem Plain.pick (h : Plain r) (g : Legal r t p) (x : p.x=early t) :
    p=walkPick t p.give p.y ∧ p.y≤1 ∧ (r.realHole=false → p.give=0) := by
  have cap := g.capacity
  rw [h.2.1,List.length_nil] at cap
  have z : p.stop=0 := by have := g.parking; have := h.1; omega
  have m : p.m=0 := by omega
  have y := g.release
  refine ⟨?_,by omega,?_⟩
  · cases p; simp only [walkPick] at *; rw [x,m,z]
  · intro e
    simp [ds,dc,e] at cap
    omega
#print axioms Plain.pick

theorem Run.greedy (run : Run t (r::rs) n) (h : Plain r) (pos : 0<r.idx)
    (order : Consecutive (r.idx+1) rs) :
    ∃ y m, y≤1 ∧ Run (lockMore (walkNext r t (takeReal true r t)) y) rs m ∧
    takeReal true r t*(r.idx-1)+cut (walkNext r t (takeReal true r t))+y+m≤n := by
  obtain ⟨p,k,g,x,tail,le⟩ := run.early_use h.1
  obtain ⟨eq,hy,real⟩ := h.pick g x
  have fee := (walk_legal h g.debit real hy).2
  have e : out r t p=lockMore (walkNext r t p.give) p.y := by
    calc
      _ = out r t (walkPick t p.give p.y) := congrArg (out r t) eq
      _ = _ := by simpa [lockMore] using walk_lock r t p.give p.y 0
  have fe : localFee r p=p.give*(r.idx-1) := (congrArg (localFee r) eq).trans fee
  rw [fe,e,(lock_add _ _ 0).2] at le
  rw [e] at tail
  by_cases ok : p.give=takeReal true r t
  · rw [← ok]; exact ⟨_,_,hy,tail,by omega⟩
  have debit := g.debit
  have facts : t.need=true ∧ r.realHole=true ∧ p.give=0 := by
    cases ht : t.need <;> cases hr : r.realHole <;>
      simp [takeReal,ht,hr] at debit real ok ⊢ <;> omega
  obtain ⟨ht,hr,hg⟩ := facts
  rw [hg] at tail le
  have need : (lockMore (walkNext r t 0) p.y).need=true := by
    simp [lockMore,walkNext,out,ht,walkPick]
  obtain ⟨m,q,low⟩ := tail.prepay need (by omega) order
  have same : prepaid (lockMore (walkNext r t 0) p.y)=lockMore (walkNext r t 1) p.y := by
    simp [prepaid,lockMore,walkNext,out,own,dc,hr,walkPick]
    <;> omega
  have diff := prepaid_cut (lockMore (walkNext r t 0) p.y)
  rw [same,(lock_add _ _ 0).2,(lock_add _ _ 0).2] at diff
  rw [same] at q
  rw [show takeReal true r t=1 by simp [takeReal,ht,hr]]
  exact ⟨_,_,hy,q,by omega⟩
#print axioms Run.greedy

end Scan
end P2775Temporal
