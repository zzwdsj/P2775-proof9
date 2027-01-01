import CorridorExit
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

def bWalk (f : Bool) (t : EntryState) : List Layer → Nat
  | [] => 0
  | r::cs => if cs.isEmpty then 0 else (flowNext f r t).b.natAbs+bWalk f (flowNext f r t) cs

theorem ready_tail (a n : Nat) :
    (a-1)+min (a-1) n*(a-1)+tri (min a (n+1)) =
    min a (n+1)*a+tri (min (a-1) n) := by
  cases a with
  | zero => simp
  | succ a =>
    rw [Nat.add_sub_cancel,show min (a+1) (n+1)=min a n+1 by omega,tri,
      Nat.succ_mul (min a n),Nat.mul_succ]
    omega
#print axioms ready_tail

theorem sweep_cost (f : Bool) (t : EntryState) (ne : cs≠[]) :
    let z := min t.a (cs.length-1)
    (sweep f t cs).2+tri z=cut (sweep f t cs).1+don f t cs*firstFee cs+
      t.l*(cs.length-1)+z*t.a+bWalk f t cs := by
  induction cs generalizing t with
  | nil => contradiction
  | cons r cs ih =>
    have fee := (don_cons f r t cs).2
    by_cases e : cs=[]
    · subst cs
      rw [show don f (flowNext f r t) []=0 by simp [don]] at fee
      simp [sweep,bWalk,tri,fee]
      <;> omega
    have tail := ih (flowNext f r t) e
    have shape := flow_shape f r t
    have len : cs.length=cs.length-1+1 := by cases cs <;> simp_all
    have diff := ready_tail t.a (cs.length-1)
    rw [← len] at diff
    have ml : t.l*cs.length=t.l*(cs.length-1)+t.l := by rw [← Nat.mul_succ, Nat.succ_eq_add_one,← len]
    simp only [shape.1,shape.2.1] at tail
    have no : cs.isEmpty=false := by simpa using e
    simp only [sweep,bWalk,no,Bool.false_eq_true,if_false,List.length_cons,Nat.add_sub_cancel]
    have lc : cut (flowNext f r t)=t.a-1+t.l+(flowNext f r t).b.natAbs := by
      rw [cut,shape.1,shape.2.1]
    simp only [flowNext] at tail lc fee ⊢
    omega
#print axioms sweep_cost

theorem preSave_cpp (f : Bool) (t : EntryState) (plain : ∀ r∈cs, Plain r)
    (ne : cs≠[]) (y : Nat) :
    let z := min t.a (cs.length-1)
    preSave f t cs y=don f t cs*firstFee cs+t.l*(cs.length-1)+z*t.a-z*(z+1)/2+
      bWalk f t cs+y*(y-1)/2 := by
  have pay := (sweep_walk f t plain).paid ne
  have fee := sweep_cost f t ne
  let z := min t.a (cs.length-1)
  have bound : tri z≤z*t.a := by
    by_cases h : z=0
    · simp [h,tri]
    have hz : z≤t.a := Nat.min_le_left _ _
    have le := Nat.mul_le_mul_left z (show z+1≤t.a*2 by omega)
    rw [← Nat.mul_assoc,← tri_twice] at le
    omega
  dsimp only at fee ⊢
  unfold z at bound
  have dv (x : Nat) : x*(x+1)/2=tri x := by rw [← tri_twice,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  rw [preSave,dv]
  omega
#print axioms preSave_cpp

theorem bWalk_cache (f : Bool) (t u : EntryState) (ha : min t.a cs.length=min u.a cs.length)
    (hb : t.b=u.b) (hn : t.need=u.need) : bWalk f t cs=bWalk f u cs := by
  induction cs generalizing t u with
  | nil => rfl
  | cons r cs ih =>
    simp only [List.length_cons] at ha
    obtain ⟨at',_,bt,_⟩ := flow_shape f r t
    obtain ⟨au,_,bu,_⟩ := flow_shape f r u
    have eq : (flowNext f r t).b=(flowNext f r u).b := by
      rw [bt,bu,hb,show min t.a 1=min u.a 1 by omega]
      simp [bonus,takeReal,hn]
    have same : (flowNext f r t).need=(flowNext f r u).need := by
      simp [flowNext,walkNext,out,walkPick,takeReal,hn]
    have q := ih (flowNext f r t) (flowNext f r u) (by omega) eq same
    rw [bWalk,bWalk,eq,q]
#print axioms bWalk_cache

end Scan
end P2775Temporal
