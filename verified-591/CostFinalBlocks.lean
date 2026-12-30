import CostFinalEntry
import MainCppStation
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}

-- Charge the tests before the m body separately. In particular a negative
-- available count and a failed first K leave no pick to pay for them.
def yTests (_r : Layer) (rs : List Layer) (t : EntryState) (s x : Nat) :=
  2+2*((List.range (1+s+1)).takeWhile
    (fun y => decide (t.a+t.l-x+y≤(rs.map targets).sum))).length

def controls (r : Layer) (rs : List Layer) (t : EntryState) :=
  2+((List.range (t.need.toNat+1)).map fun d =>
    if cppAvail rs t d<0 then 1 else
      4+((List.range (r.canStop+1)).map fun s =>
        2+((List.range (min t.a (1+s)+1)).map (yTests r rs t s)).sum).sum).sum

theorem control_bound (r : Layer) (rs : List Layer) (t : EntryState) (bit : r.canStop≤1) :
    controls r rs t≤114 := by
  have need : t.need.toNat≤1 := by cases t.need <;> decide
  unfold controls
  refine Nat.le_trans (Nat.add_le_add_left (map_cap _ _ 56 ?_) 2) ?_
  · intro d _
    split
    · decide
    refine Nat.le_trans (Nat.add_le_add_left (map_cap _ _ 26 ?_) 4) ?_
    · intro s m
      have := List.mem_range.mp m
      refine Nat.le_trans (Nat.add_le_add_left (map_cap _ _ 8 ?_) 2) ?_
      · intro x _
        have h := (List.takeWhile_sublist (l:=List.range (1+s+1))
          (fun y => decide (t.a+t.l-x+y≤(rs.map targets).sum))).length_le
        rw [List.length_range] at h
        unfold yTests
        omega
      · rw [List.length_range]; omega
    · rw [List.length_range]; omega
  · rw [List.length_range]; omega
#print axioms control_bound

def stationFee (L : Calls) (B : Nat) (r : Layer) (rs : List Layer) :=
  prefixFee r.side.length+4+(L.map fun x => controls r rs x.1).sum+
    2*(cppStation r rs L).length+(stationCalls L B r rs).length*saveCharge

theorem station_fee (n : Nat) (L : Calls) (B : Nat) (r : Layer) (rs : List Layer)
    (bit : r.canStop≤1) :
    stationFee L B r rs≤8*stationUnits n L B r rs := by
  have a : (cppStation r rs L).length≤L.length*(36*(r.side.length+1)) := by
    apply friend_flat
    rintro ⟨t,v⟩ _
    rw [List.length_map,cpp_picks]
    exact friend_picks r rs t bit
  have := map_cap L (fun x => controls r rs x.1) 114 (fun x _ => control_bound r rs x.1 bit)
  have := (prefix_life r.side.length).1
  have := Nat.mul_le_mul_left L.length
    (show 114+2*(36*(r.side.length+1))≤288*(r.side.length+2) by omega)
  rw [Nat.mul_add L.length 114,Nat.mul_left_comm L.length 2] at this
  dsimp only [stationFee,stationUnits]
  omega
#print axioms station_fee

-- The cache state for every successor is exactly fetch's second component.
def requestFee (on : Bool) (n B : Nat) (cs rs : List Layer) : Cache → List Request → Nat
  | _,[] => 0
  | a,x::xs =>
    let next := fetch on n cs a x
    4+(if on && (a (slot n cs x)).isSome then 0 else cs.length-1)+
      2*((emitY B cs rs x next.1).length+1)+
      requestFee on n B cs rs next.2 xs

theorem request_fee (on : Bool) (n B : Nat) (cs rs : List Layer) (a : Cache) (xs : List Request) :
    requestFee on n B cs rs a xs≤xs.length*4+missSteps on n cs a xs+xs.length*(cs.length+2)*2 := by
  induction xs generalizing a with
  | nil => simp [requestFee,missSteps]
  | cons x xs ih =>
    have e (w : Nat) : (emitY B cs rs x w).length≤cs.length+1 := by
      rw [emitY]
      rw [List.length_map]
      apply Nat.le_trans (List.takeWhile_sublist _).length_le
      unfold yValues
      dsimp only
      split
      · rw [List.length_range]; omega
      simp
    have h := e (fetch on n cs a x).1
    have := ih (fetch on n cs a x).2
    rw [requestFee,missSteps,List.length_cons,Nat.succ_mul xs.length (cs.length+2)]
    omega
#print axioms request_fee

def corridorFee (n : Nat) (L : Calls) (B : Nat) (cs rs : List Layer) :=
  let on := decide (8≤cs.length ∧ 64≤L.length)
  let out := cachedCalls n L B cs rs
  -- detection, first, sum, cache fill/release, requests and saves
  (cs.length+1)+((cs.takeWhile fun r => !r.realHole).length+1)+(cs.length+1)+
    (if on then 2*cacheSpace n cs.length else 0)+
    requestFee on n B cs rs cold (requests cs L)+out.length*saveCharge+
    3*(switchRow out).length+2

theorem corridor_fee (n K H : Nat) (L : Calls) (B : Nat) (cs rs : List Layer)
    (cf : Certified n K H (cachedCalls n L B cs rs)) :
    corridorFee n L B cs rs≤2*chainUnits n L B cs rs := by
  have x := (List.takeWhile_sublist (l:=cs) fun r => !r.realHole).length_le
  have y := request_fee (decide (8≤cs.length ∧ 64≤L.length)) n B cs rs cold (requests cs L)
  have := cf.2.2.1
  dsimp only [corridorFee,chainUnits,cacheSpace]
  omega
#print axioms corridor_fee

theorem terminal_fee (n : Nat) (L : Calls) (r : Layer) (cap : L.length≤36*(n*n)) :
    prefixFee r.side.length+2*L.length+4≤8*stationCharge (n*n) r.side.length := by
  have := (prefix_life r.side.length).1
  unfold stationCharge advanceCharge
  omega
#print axioms terminal_fee
end P2775Temporal.Scan.Phys
