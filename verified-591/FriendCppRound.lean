import FriendCppTrial
import CountedEntry
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged

def audit (n K H : Nat) (p : Trials) {rs : List Layer} (q : LoopPlan rs)
    (L : Calls) (B : Nat) : Nat × Prop :=
  if L.isEmpty then (0,True) else
  match q with
  | .last (r:=r) _ => (stationCharge (n*n) r.side.length,True)
  | .station (r:=r) (rs:=tail) _ _ t =>
    let M := stationCalls L B r tail
    let a := audit n K H p t (switchRow M) B
    (stationUnits n L B r tail + a.1,Before tail (stationStream (pricesOf L) infCost r tail) ∧ Certified n K H M ∧ a.2)
  | .chain (cs:=cs) (rs:=tail) _ _ _ t =>
    let M := cachedCalls n L B cs tail
    let cur := switchRow M
    let C := cppPolicy n p cs tail cur B
    let a := if C<B then audit n K H p t (reduceCalls cur tail C) C
             else audit n K H p t cur B
    (chainUnits n L B cs tail + a.1,
      Before tail (corridorStream (pricesOf L) infCost cs tail) ∧
      (∀ x∈requests cs L, Address (cs.length+1) (2*n+1) (x.1.1.need.toNat+x.2.toNat)
        (min x.1.1.a cs.length) n x.1.1.b ∧ slot n cs x<3*(cs.length+1)*(2*n+1)) ∧
      Certified n K H M ∧ a.2)

variable {n K H : Nat} {rs : List Layer}
theorem audit_ok (q : LoopPlan rs) (p : Trials) (B : Nat) (L : Calls)
    (hi : n<1000) (tk : K<n) (hh : H<n) (h : FrameOK n K H rs L)
    (tr : friendTrace n K H (cppPolicy n p) q L B) :
    (audit n K H p q L B).2 ∧
    (audit n K H p q L B).1 ≤ (q.exec n K H p L B blank.loc).bill := by
  induction q generalizing B L with
  | last =>
    cases L <;> simp [audit,LoopPlan.exec]
  | @station r tail g bit q ih =>
    cases L with
    | nil => simp [audit,LoopPlan.exec]
    | cons x xs =>
      rw [friendTrace] at tr
      have st := station_calls (x::xs) B r tail
      have safe := safe_station (B:=B) h.safe h.env g.1 bit
      rw [← st] at safe
      rw [station_stream g.1 bit] at st
      obtain ⟨out,next⟩ := FrameOK.next (cs:=[r]) (rs:=tail) h hi safe
        (by intro t c m; rw [st] at m; exact m.2.1)
      obtain ⟨good,lim⟩ := ih B _ next tr.2.2.2.2
      simp only [audit,LoopPlan.exec,List.isEmpty_cons,Bool.false_eq_true,if_false,out,Execution.charge]
      exact ⟨⟨before_station h hi tk hh g bit,certify hi tk hh tr.2.2.2.1 safe,good⟩,
        Nat.add_le_add (station_units _ bit tr.1) lim⟩
  | @chain cs tail ne plain edge q ih =>
    cases L with
    | nil => simp [audit,LoopPlan.exec]
    | cons x xs =>
      rw [friendTrace] at tr
      have st := chain_calls (x::xs) B cs tail
      have safe := safe_chain (B:=B) h.safe h.env plain ne
      rw [← st] at safe
      rw [corridor_stream] at st
      obtain ⟨out,next⟩ := h.next hi safe
        (by intro t c m; rw [st] at m; exact m.2.1)
      have cf := certify hi tk hh tr.2.2.2.1 safe
      have sub := tr.2.2.2.2
      have ce := cached_calls (B:=B) (rs:=tail) (h.flow tk hh) plain ne
      have cost := chain_units (B:=B) (rs:=tail) plain ne (h.flow tk hh) tr.1
      simp only [audit,LoopPlan.exec,List.isEmpty_cons,Bool.false_eq_true,if_false,ce,out,Execution.charge]
      split
      · rename_i lt
        rw [if_pos lt] at sub
        obtain ⟨good,lim⟩ := ih _ _ (next.reduce _) sub
        exact ⟨⟨before_chain h hi tk hh plain ne,query_address h hi tk hh,cf,good⟩,Nat.add_le_add cost lim⟩
      · rename_i ge
        rw [if_neg ge] at sub
        obtain ⟨good,lim⟩ := ih B _ next sub
        exact ⟨⟨before_chain h hi tk hh plain ne,query_address h hi tk hh,cf,good⟩,Nat.add_le_add cost lim⟩
#print axioms audit_ok

theorem job_round {T : RootedTree} {W : World} (j : Job T W) (p : Trials) (B : Nat) :
    let rs := rows T W.robot W.holes
    let L := j.adj.countedEntries W.robot W.holes B
    let a := audit T.vertices.length (rs.map targets).sum (rs.map holes).sum p
      (treePlan j.va j.vs j.ns) L B
    a.2 ∧ a.1≤(j.roundExec p B blank.loc).bill := by
  simp only [j.adj.counted_entries j.vs j.ns,j.adj.entries_eq j.vs j.ns j.va j.ha]
  obtain ⟨tk,hh,_⟩ := capacity_totals j.vs j.va
  exact audit_ok _ _ _ _ j.hi tk hh (j.first_frame B) (j.friend_memory _ B)
#print axioms job_round
end P2775Temporal.Scan.Phys
