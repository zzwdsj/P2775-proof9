import CorridorCost
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

def extraHole (r : Layer) := if r.idx=1 then 1 else 0
def holeRoom (r : Layer) := holes r+extraHole r

def lb (room : Layer → Nat) : List Layer → Nat → Nat
  | [], _ => 0
  | r::rs,q => q+lb room rs (q-room r)

def lower (rs : List Layer) (t : EntryState) :=
  lb targets rs (right t)+lb holeRoom rs (left t)

theorem lb_mono (room : Layer → Nat) (rs : List Layer) (h : a≤b) :
    lb room rs a≤lb room rs b := by
  induction rs generalizing a b with
  | nil => exact Nat.le_refl _
  | cons r rs ih => exact Nat.add_le_add h (ih (Nat.sub_le_sub_right h _))
#print axioms lb_mono

theorem lb_zero (room : Layer → Nat) (rs : List Layer) : lb room rs 0=0 := by
  induction rs <;> simp_all [lb]
#print axioms lb_zero

theorem lower_cpp (rs : List Layer) (t : EntryState) :
    lower rs t=if 0≤t.b then lb targets rs (t.a+t.l+t.b.toNat)
      else lb targets rs (t.a+t.l)+lb holeRoom rs (-t.b).toNat := by
  unfold lower right left
  split
  · rw [show (-t.b).toNat=0 by omega,lb_zero,Nat.add_zero]
  · rw [show t.b.toNat=0 by omega,Nat.add_zero]
#print axioms lower_cpp

theorem lower_cut (t : EntryState) (ne : rs≠[]) : cut t≤lower rs t := by
  cases rs with
  | nil => contradiction
  | cons r rs => simp only [cut,lower,lb,right,left]; omega
#print axioms lower_cut

theorem Run.lower_bound (g : Run t rs n) : lower rs t≤cut t+n := by
  induction g with
  | nil => simp [lower,lb]
  | @cons t r p rs n l tail ih =>
    have hr := l.right_bound
    have hl := l.left_bound.2
    have need := l.balance.2
    have rt := lb_mono targets rs (show right t-targets r≤right (out r t p) by omega)
    have lt := lb_mono holeRoom rs (show left t-holeRoom r≤left (out r t p) by
      unfold holeRoom extraHole; omega)
    have eq : cut t=right t+left t := by unfold cut right left; omega
    rw [lower] at ih
    rw [lower,lb,lb,eq]
    omega
#print axioms Run.lower_bound

theorem extra_sum (o : Consecutive i rs) (later : 1<i) : (rs.map extraHole).sum=0 := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨e,h⟩ := consecutive_cons.mp o
    rw [List.map_cons,List.sum_cons,ih h (by omega)]
    simp [extraHole,show r.idx≠1 by omega]
#print axioms extra_sum

def Fits (rs : List Layer) (t : EntryState) :=
  right t≤(rs.map targets).sum ∧ left t+t.need.toNat≤(rs.map holes).sum

theorem Run.fits (g : Run t rs n) (o : Consecutive i rs) (later : 1<i) : Fits rs t := by
  obtain ⟨r,_,l⟩ := g.capacity
  have z := extra_sum o later
  unfold extraHole at z
  rw [z,Nat.add_zero] at l
  exact ⟨r,l⟩
#print axioms Run.fits

theorem Run.entry_room (g : Run t rs n) (o : Consecutive 1 rs) :
    right t≤(rs.map targets).sum ∧ max (left t) t.need.toNat≤(rs.map holes).sum := by
  suffices left t≤(rs.map holes).sum from ⟨g.capacity.1,by have := g.capacity.2.1; omega⟩
  cases g with
  | nil h => simp [left,h.2.2.1]
  | @cons _ r p rs n l q =>
    have fit := q.fits (consecutive_cons.mp o).2 (by decide)
    rw [List.map_cons,List.sum_cons]
    have lim := fit.2
    cases hn : t.need with
    | true =>
      have := l.left_bound.2
      rw [hn,Bool.toNat_true] at this
      split at this <;> omega
    | false =>
      have cap := l.capacity
      have use := l.use
      have zero : p.give=0 := by have := l.debit; simp [hn] at this; exact this
      have room : own r t p+p.m≤holes r := by
        cases e : r.realHole <;> simp [own,holes,dc,e,zero,hn] <;> omega
      have bal : (out r t p).b=t.b+(own r t p:Int)+p.m-1-p.stop+p.x := rfl
      unfold left at *
      omega
#print axioms Run.entry_room

end Scan
end P2775Temporal
