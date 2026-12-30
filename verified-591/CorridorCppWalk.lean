import CorridorCppStep
import FriendInt
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {i n : Nat} {cs : List Layer} {t : EntryState} {f : Bool}

def cppSteps (i : Nat) (cs : List Layer) (t : EntryState) (f : Bool) :=
  (cppDeltas i (cppFirst i cs) t f i cs).dropLast

def cppWalk (i : Nat) (cs : List Layer) (t : EntryState) (f : Bool) :=
  friendScan (cppSteps i cs t f) t.b 0

theorem flow_q (cs : List Layer) (t : EntryState) (f : Bool) (k : Nat) (w : Int) :
    (friendScan ((flowDeltas f t cs).take k) t.b w).1=(sweep f t (cs.take k)).1.b := by
  induction cs generalizing k w t with
  | nil => simp [flowDeltas,friendScan,sweep]
  | cons r cs ih =>
    cases k with
    | zero => simp [friendScan,sweep]
    | succ k =>
      simp only [flowDeltas,List.take_succ_cons,friendScan,sweep]
      rw [show t.b+((flowNext f r t).b-t.b)=(flowNext f r t).b by omega]
      exact ih _ _ _
#print axioms flow_q

theorem flow_w (cs : List Layer) (t : EntryState) (f : Bool) (w : Int) :
    (friendScan (flowDeltas f t cs).dropLast t.b w).2=w+↑(bWalk f t cs) := by
  induction cs generalizing t w with
  | nil => simp [flowDeltas,friendScan,bWalk]
  | cons r cs ih =>
    cases cs with
    | nil => simp [flowDeltas,friendScan,bWalk]
    | cons z zs =>
      have e : (flowDeltas f t (r::z::zs)).dropLast=
          ((flowNext f r t).b-t.b)::(flowDeltas f (flowNext f r t) (z::zs)).dropLast := rfl
      rw [e,friendScan,show t.b+((flowNext f r t).b-t.b)=(flowNext f r t).b by omega,ih]
      simp [bWalk,Int.add_assoc]
#print axioms flow_w

theorem cpp_walk (pos : 0<i) (o : Consecutive i cs) (m : Mode f t cs) :
    (cppWalk i cs t f).2=↑(bWalk f t cs) ∧
    (cppSteps i cs t f).length=cs.length-1 ∧
    ∀ k, k≤cs.length →
      (friendScan ((cppDeltas i (cppFirst i cs) t f i cs).take k) t.b 0).1=
        (sweep f t (cs.take k)).1.b := by
  obtain ⟨eq,len,_⟩ := (cpp_cursor pos o m).deltas
  unfold cppWalk cppSteps
  refine ⟨?_,by rw [List.length_dropLast,len],?_⟩
  · rw [eq,flow_w,Int.zero_add]
  intro k _
  rw [eq,flow_q]
#print axioms cpp_walk

def CppWalkRange (i : Nat) (cs : List Layer) (t : EntryState) (f : Bool) : Prop :=
  let xs := cppSteps i cs t f
  (∀ d∈xs, -1≤d ∧ d≤1) ∧ xs.length=cs.length-1 ∧
  ∀ k : Nat, let z := friendScan (xs.take k) t.b 0
             z.1.natAbs≤1998 ∧ 0≤z.2 ∧ z.2≤1996002

theorem cpp_walk_range (pos : 0<i) (o : Consecutive i cs) (m : Mode f t cs)
    (hi : n<1000) (le : cs.length≤n) (b : -(n:Int)≤t.b ∧ t.b≤(n:Int)) :
    CppWalkRange i cs t f ∧ 0≤(cppWalk i cs t f).2 ∧ (cppWalk i cs t f).2≤1996002 := by
  have bd := (cpp_cursor pos o m).deltas.2.2
  have len := (cpp_walk pos o m).2.1
  have step : ∀ d∈cppSteps i cs t f, -1≤d ∧ d≤1 :=
    fun d h => bd d ((List.dropLast_sublist _).subset h)
  have all (k : Nat) :
      let z := friendScan ((cppSteps i cs t f).take k) t.b 0
      z.1.natAbs≤1998 ∧ 0≤z.2 ∧ z.2≤1996002 := by
    apply friend_walk
    · exact fun d h => step d (List.mem_of_mem_take h)
    · rw [List.length_take]; omega
    · rw [List.length_take]; omega
  have full := all (cppSteps i cs t f).length
  rw [List.take_length] at full
  exact ⟨⟨step,len,all⟩,full.2⟩
#print axioms cpp_walk_range

theorem cpp_singleton (i : Nat) (r : Layer) (t : EntryState) (f : Bool) :
    cppWalk i [r] t f=(t.b,0) := rfl
#print axioms cpp_singleton

theorem cpp_last_donor
    (last : cppFirst i cs+1=i+cs.length) :
    (cppWalk i cs t true).2=(cppWalk i cs t false).2 ∧
    (cppExit i cs t true).b=(cppExit i cs t false).b-1 := by
  have skip (u : Nat) (xs : List Layer) (e : cppFirst i cs+1=u+xs.length) :
      (cppDeltas i (cppFirst i cs) t true u xs).dropLast=
      (cppDeltas i (cppFirst i cs) t false u xs).dropLast := by
    induction xs generalizing u with
    | nil => rfl
    | cons r rs ih =>
      cases rs with
      | nil => rfl
      | cons z zs =>
        simp only [List.length_cons] at e
        have d : cppDelta i u (cppFirst i cs) t true r=cppDelta i u (cppFirst i cs) t false r := by
          simp [cppDelta,cppCenter,show u≠cppFirst i cs by omega]
        change cppDelta i u (cppFirst i cs) t true r ::
          (cppDeltas i (cppFirst i cs) t true (u+1) (z::zs)).dropLast =
          cppDelta i u (cppFirst i cs) t false r ::
          (cppDeltas i (cppFirst i cs) t false (u+1) (z::zs)).dropLast
        rw [d,ih (u+1) (by simp only [List.length_cons]; omega)]
  constructor
  · unfold cppWalk cppSteps; rw [skip _ _ last]
  · simp only [cppExit,Bool.toNat_true,Bool.toNat_false]; omega
#print axioms cpp_last_donor
end Scan
end P2775Temporal
