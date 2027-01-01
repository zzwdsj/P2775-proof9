import FriendCost
import FriendLoops
import StoreAdvance
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {K H n : Nat} {rs : List Layer} {L : Calls}
def friendStore (n K H : Nat) (M : Calls) :=
  let S := M.foldl (storeAdd K H) blank
  InRange K H M ∧ Stored K H S M ∧ S.keys.length ≤ 4*(n*n) ∧
  clearLoc K H S.loc S.keys = blank.loc ∧ emitRows K H S = switchRow M ∧
  (switchRow M).length ≤ 36*(n*n)

theorem friend_advance (hi : n<1000) (tk : K<n) (hh : H<n)
    (ta : (rs.map targets).sum≤K) (ho : (rs.map holes).sum≤H)
    (safe : SafeTable n rs (pricesOf L)) (fit : ∀ t c, pricesOf L t c → Fits rs t) :
    friendStore n K H L ∧ SafeTable n rs (pricesOf (switchRow L)) := by
  have range : InRange K H L := by
    rintro ⟨t,c⟩ m
    obtain ⟨a,b,d,_⟩ := where_safe (fit t c m) ta ho
    exact ⟨d,a,b⟩
  have st := stored_fold range
  have cap := live_capacity (Nat.lt_of_le_of_lt ta tk) (Nat.lt_of_le_of_lt ho hh) fit
  obtain ⟨bd,nx⟩ := safe_pack safe hi (grouped_enum L)
  rw [← switch_spec bd] at nx
  exact ⟨⟨range,st,by rw [st.2.2.1,List.length_reverse]; exact cap,
    clear_all st.1,emit_spec st,switch_size bd cap⟩,nx⟩
#print axioms friend_advance

def friendTrace (n K H : Nat) (policy : Policy) {rs : List Layer} (q : LoopPlan rs)
    (L : Calls) (B : Nat) : Prop :=
  L.length ≤ 36*(n*n) ∧ SafeTable n rs (pricesOf L) ∧
  match q with
  | .last _ => True
  | .station (r:=r) (rs:=tail) _ _ p =>
    let M := stationCalls L B r tail
    M.length ≤ L.length*(36*(r.side.length+1)) ∧ friendStore n K H M ∧
      friendTrace n K H policy p (switchRow M) B
  | .chain (cs:=cs) (rs:=tail) _ _ _ p =>
    let M := chainCalls L B cs tail
    let cur := switchRow M
    let C := policy cs tail cur B
    M.length ≤ L.length*(2*(cs.length+1)) ∧ friendStore n K H M ∧
      (if C<B then friendTrace n K H policy p (reduceCalls cur tail C) C
       else friendTrace n K H policy p cur B)

theorem friend_trace (hi : n<1000) (tk : K<n) (hh : H<n)
    (ta : (rs.map targets).sum≤K) (ho : (rs.map holes).sum≤H)
    (env : SafeList n rs) (safe : SafeTable n rs (pricesOf L)) (size : L.length ≤ 36*(n*n))
    (policy : Policy) (q : LoopPlan rs) (B : Nat) : friendTrace n K H policy q L B := by
  induction q generalizing L B with
  | last => rw [friendTrace]; exact ⟨size,safe,trivial⟩
  | @station r tail g bit p ih =>
    simp only [List.map_cons,List.sum_cons] at ta ho
    have t : (tail.map targets).sum≤K := by omega
    have h : (tail.map holes).sum≤H := by omega
    have a := safe_station (B:=B) safe env g.1 bit
    rw [← station_calls] at a
    obtain ⟨st,nx⟩ := friend_advance hi tk hh t h a (by
      rw [station_calls,station_stream g.1 bit]
      exact fun _ _ m => m.2.1)
    rw [friendTrace]
    exact ⟨size,safe,friend_station_calls L B r tail bit,st,
      ih t h (fun _ m => env _ (.tail _ m)) nx st.2.2.2.2.2 B⟩
  | @chain cs tail ne plain edge p ih =>
    have app (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
      induction a with
      | nil => simp
      | cons x xs ih => simp [ih,Nat.add_assoc]
    simp only [List.map_append,app] at ta ho
    have t : (tail.map targets).sum≤K := by omega
    have h : (tail.map holes).sum≤H := by omega
    have a := safe_chain (B:=B) safe env plain ne
    rw [← chain_calls] at a
    obtain ⟨st,nx⟩ := friend_advance hi tk hh t h a (by
      rw [chain_calls,corridor_stream]
      exact fun _ _ m => m.2.1)
    have ev : SafeList n tail := fun _ m => env _ (List.mem_append_right _ m)
    rw [friendTrace]
    refine ⟨size,safe,friend_chain_calls L B cs tail,st,?_⟩
    dsimp only
    split
    · apply ih t h ev
      · rw [reduce_spec]; exact fun _ _ m => nx _ _ m.1
      · exact Nat.le_trans List.filter_sublist.length_le st.2.2.2.2.2
    · exact ih t h ev nx st.2.2.2.2.2 B
#print axioms friend_trace

theorem friend_read (M : Nat) (L : Calls) : (readInit M L).length ≤ 6*(M*M) := by
  rw [readInit,List.length_map]
  refine Nat.le_trans List.filter_sublist.length_le ?_
  unfold initStates
  refine Nat.le_trans (friend_flat _ _ (M*M) ?_) (by simp)
  intro j _
  refine Nat.le_trans (friend_flat _ _ M ?_) (by simp)
  simp
#print axioms friend_read

theorem Job.friend_memory {W : World} (j : Job T W) (policy : Policy) (B : Nat) :
    let rs := rows T W.robot W.holes
    friendTrace T.vertices.length (rs.map targets).sum (rs.map holes).sum policy
      (treePlan j.va j.vs j.ns) (j.adj.start W.robot W.holes B) B := by
  intro rs
  obtain ⟨tk,hh,_⟩ := capacity_totals j.vs j.va
  apply friend_trace j.hi tk hh (Nat.le_refl _) (Nat.le_refl _) (safe_rows j.vs _)
  · rw [j.adj.start_spec j.vs j.ns j.va j.ha j.hi]; exact safe_start j.vs j.ns j.va j.ha
  · apply Nat.le_trans (friend_read _ _)
    have w : initWidth T W.robot W.holes ≤ T.vertices.length := by unfold initWidth; omega
    exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul w w)
#print axioms Job.friend_memory
end Scan
end P2775Temporal
