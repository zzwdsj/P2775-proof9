import MainCppAccess
import FriendArithmetic
import FriendMemory
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {i n k : Nat} {cs : List Layer} {t : EntryState} {f : Bool}

theorem flow_internal (cs : List Layer) (s : EntryState) (f : Bool) (w : Int)
    (k : Nat) (lt : k<cs.length) :
    friendScan ((flowDeltas f s cs).dropLast.take k) s.b w=
      ((sweep f s (cs.take k)).1.b,w+↑(bWalk f s (cs.take (k+1)))) := by
  induction k generalizing cs s w with
  | zero =>
    cases cs with
    | nil => simp at lt
    | cons => simp [friendScan,sweep,bWalk]
  | succ k ih =>
    match cs with
    | [] | [_] => simp at lt
    | r::z::zs =>
      have e : (flowDeltas f s (r::z::zs)).dropLast=
          ((flowNext f r s).b-s.b)::(flowDeltas f (flowNext f r s) (z::zs)).dropLast := rfl
      rw [e,List.take_succ_cons,friendScan,
        show s.b+((flowNext f r s).b-s.b)=(flowNext f r s).b by omega]
      simp only [List.length_cons] at lt
      rw [ih _ _ _ (by simp only [List.length_cons]; omega)]
      simp [List.take_succ_cons,sweep,bWalk,flowNext,Int.add_assoc]
#print axioms flow_internal

theorem cpp_prefix_qw (pos : 0<i) (o : Consecutive i cs) (m : Mode f t cs)
    (lt : k<cs.length) :
    friendScan ((cppSteps i cs t f).take k) t.b 0=
      ((sweep f t (cs.take k)).1.b,↑(bWalk f t (cs.take (k+1)))) := by
  rw [cppSteps,(cpp_cursor pos o m).deltas.1,flow_internal _ _ _ _ _ lt,Int.zero_add]
#print axioms cpp_prefix_qw

def cppSlotInt (n r : Nat) (t : EntryState) (f : Bool) : Int :=
  (((t.need.toNat:Int)+f.toNat)*(r+1)+min t.a r)*(2*(n:Int)+1)+t.b+n

theorem cpp_slot_int {x : Request} (q : QueryOK n cs x) :
    cppSlotInt n cs.length x.1.1 x.2=↑(slot n cs x) ∧
    0≤cppSlotInt n cs.length x.1.1 x.2 ∧
    cppSlotInt n cs.length x.1.1 x.2<↑(3*(cs.length+1)*(2*n+1) : Nat) := by
  have eq : cppSlotInt n cs.length x.1.1 x.2=↑(slot n cs x) := by
    have b := q.1
    simp only [cppSlotInt,slot,cacheId,addr,Int.natCast_add,Int.natCast_mul,
      Int.natCast_one,show ((2:Nat):Int)=2 by rfl,Int.toNat_of_nonneg (by omega : 0≤x.1.1.b+n)]
    omega
  have lim := query_bound q
  exact ⟨eq,by rw [eq]; omega⟩
#print axioms cpp_slot_int
end Scan
end P2775Temporal
