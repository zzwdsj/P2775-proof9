import FrameRun
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Trace

structure Execution where
  result : Nat × List Nat
  loc : Locations
  bill : Nat

def Execution.charge (c : Nat) (e : Execution) := {e with bill:=c+e.bill}

def LoopPlan.exec (n K H : Nat) (p : Trials) {rs : List Layer} (q : LoopPlan rs)
    (L : Calls) (B : Nat) (loc : Locations) : Execution :=
  if L.isEmpty then ⟨(B,[]),loc,0⟩ else
  match q with
  | .last (r:=r) _ => ⟨(B,endCalls L B r),loc,stationCharge (n*n) r.side.length⟩
  | .station (r:=r) (rs:=tail) _ _ t =>
    let out := drain K H loc (stationCalls L B r tail)
    Execution.charge (stationCharge (n*n) r.side.length) (t.exec n K H p out.1 B out.2)
  | .chain (cs:=cs) (rs:=tail) _ _ _ t =>
    let out := drain K H loc (cachedCalls n L B cs tail)
    let C := cppPolicy n p cs tail out.1 B
    Execution.charge (chainCharge n cs.length)
      (if C<B then t.exec n K H p (reduceCalls out.1 tail C) C out.2
       else t.exec n K H p out.1 B out.2)

variable {n K H : Nat} {rs : List Layer}
theorem exec_empty (q : LoopPlan rs) (p : Trials) (B : Nat) (z : Locations) :
    q.exec n K H p [] B z=⟨(B,[]),z,0⟩ := by
  cases q <;> rw [LoopPlan.exec] <;> rfl
#print axioms exec_empty

theorem exec_run (q : LoopPlan rs) (p : Trials) (B : Nat) (L : Calls)
    (hi : n<1000) (tk : K<n) (hh : H<n) (h : FrameOK n K H rs L) :
    let e := q.exec n K H p L B blank.loc
    e.result=q.run (cppPolicy n p) L B ∧ e.loc=blank.loc ∧ Charges n rs e.bill := by
  induction q generalizing B L with
  | @last r a =>
    cases L with
    | nil => rw [exec_empty,empty_exit]; exact ⟨rfl,rfl,.halt⟩
    | cons => exact ⟨rfl,rfl,by simpa [LoopPlan.exec] using
        (Charges.single (n:=n) (r:=r) (Charges.halt (rs:=[])))⟩
  | @station r tail g bit q ih =>
    cases L with
    | nil => rw [exec_empty,empty_exit]; exact ⟨rfl,rfl,.halt⟩
    | cons x xs =>
      have st := station_calls (x::xs) B r tail
      have safe := safe_station (B:=B) h.safe h.env g.1 bit
      rw [← st] at safe
      rw [station_stream g.1 bit] at st
      obtain ⟨out,next⟩ := FrameOK.next (cs:=[r]) (rs:=tail) h hi safe
        (by intro t c m; rw [st] at m; exact m.2.1)
      obtain ⟨a,b,c⟩ := ih B _ next
      simp only [LoopPlan.exec,List.isEmpty_cons,Bool.false_eq_true,if_false,out,LoopPlan.run]
      exact ⟨a,b,.single c⟩
  | @chain cs tail ne plain edge q ih =>
    cases L with
    | nil => rw [exec_empty,empty_exit]; exact ⟨rfl,rfl,.halt⟩
    | cons x xs =>
      have st := chain_calls (x::xs) B cs tail
      have safe := safe_chain (B:=B) h.safe h.env plain ne
      rw [← st] at safe
      rw [corridor_stream] at st
      obtain ⟨out,next⟩ := h.next hi safe
        (by intro t c m; rw [st] at m; exact m.2.1)
      simp only [LoopPlan.exec,List.isEmpty_cons,Bool.false_eq_true,if_false,
        cached_calls (h.flow tk hh) plain ne,out,LoopPlan.run]
      split
      · obtain ⟨a,b,c⟩ := ih (cppPolicy n p cs tail (switchRow (chainCalls (x::xs) B cs tail)) B) _ (next.reduce _)
        exact ⟨a,b,.chain ne c⟩
      obtain ⟨a,b,c⟩ := ih B _ next
      exact ⟨a,b,.chain ne c⟩
#print axioms exec_run
end Scan
end P2775Temporal
