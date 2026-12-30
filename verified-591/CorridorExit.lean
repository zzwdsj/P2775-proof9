import Corridor
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

def firstFee : List Layer → Nat
  | [] => 0
  | r::cs => if r.realHole then r.idx-1 else firstFee cs

def don (f : Bool) (t : EntryState) (cs : List Layer) :=
  (f && t.need && cs.any Layer.realHole).toNat

def bonus (r : Layer) (t : EntryState) :=
  if r.idx=1 ∧ t.need=true ∧ r.realHole=false then 1 else 0

def beginBonus (t : EntryState) : List Layer → Nat
  | [] => 0
  | r::_ => bonus r t

def flowNext (f : Bool) (r : Layer) (t : EntryState) :=
  walkNext r t (takeReal f r t)

theorem flow_shape (f : Bool) (r : Layer) (t : EntryState) :
    (flowNext f r t).a=t.a-1 ∧ (flowNext f r t).l=t.l ∧
    (flowNext f r t).b=t.b+r.realHole.toNat+(bonus r t:Int)-takeReal f r t-1+min t.a 1 ∧
    (flowNext f r t).need.toNat+takeReal f r t=t.need.toNat := by
  cases hr : r.realHole <;> cases hn : t.need <;> cases f <;>
    simp [flowNext,walkNext,walkPick,out,dc,own,early,takeReal,bonus,hr,hn]
  all_goals repeat' first | omega | split
#print axioms flow_shape

theorem don_cons (f : Bool) (r : Layer) (t : EntryState) (cs : List Layer) :
    don f t (r::cs)=takeReal f r t+don f (flowNext f r t) cs ∧
    don f t (r::cs)*firstFee (r::cs)=takeReal f r t*(r.idx-1)+
      don f (flowNext f r t) cs*firstFee cs := by
  cases hr : r.realHole <;> cases hn : t.need <;> cases f <;>
    simp [don,firstFee,takeReal,flowNext,walkNext,walkPick,out,hr,hn]
#print axioms don_cons

theorem bonus_zero (t : EntryState) (o : Consecutive i cs) (hi : 1<i) :
    beginBonus t cs=0 := by
  cases cs with
  | nil => rfl
  | cons r cs =>
    have := (consecutive_cons.mp o).1
    simp [beginBonus,bonus,show r.idx≠1 by omega]
#print axioms bonus_zero

theorem sweep_exit (f : Bool) (t : EntryState) (pos : 0<i) (o : Consecutive i cs) :
    let u := (sweep f t cs).1
    u.a=t.a-cs.length ∧ u.l=t.l ∧ u.need.toNat+don f t cs=t.need.toNat ∧
    u.b=t.b+((cs.map (fun r => r.realHole.toNat)).sum:Int)+beginBonus t cs-
      don f t cs-cs.length+min t.a cs.length := by
  induction cs generalizing t i with
  | nil => simp [sweep,don,beginBonus]
  | cons r cs ih =>
    obtain ⟨_,order⟩ := consecutive_cons.mp o
    have tail := ih (flowNext f r t) (by omega) order
    rw [bonus_zero _ order (by omega)] at tail
    have next := flow_shape f r t
    have give := (don_cons f r t cs).1
    simp only [sweep,List.length_cons,List.map_cons,List.sum_cons,beginBonus]
    simp only [flowNext] at tail next give
    exact ⟨by omega,by omega,by omega,by omega⟩
#print axioms sweep_exit

end Scan
end P2775Temporal
