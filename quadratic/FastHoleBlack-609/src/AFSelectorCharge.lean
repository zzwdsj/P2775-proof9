import AFParkingRun
import Bounds
import Selector
namespace P2775Temporal.AFBridge

open Audit
structure BigFourWork where
  rows : Nat
  cols : Nat
  cmp : Nat
  scans : Nat
  cmpT : Nat
  scansT : Nat
  starts : Nat
  stops : Nat
  pushes : Nat

def BigFourWork.probeBill (w : BigFourWork) :=
  2*(w.cmp+w.cmpT)+w.rows+w.cols+w.starts+w.stops

def BigFourWork.sound (w : BigFourWork) : Prop :=
  Trace w.rows w.cols w.cmp w.scans ∧ Trace w.cols w.rows w.cmpT w.scansT ∧
  w.pushes≤4*w.cols ∧ w.starts≤10*w.rows+w.pushes ∧ w.stops≤10*w.rows+w.pushes

theorem four_work_local (w : BigFourWork) (h : w.sound) :
    w.probeBill≤37*w.rows+25*w.cols := by
  obtain ⟨a,b,q,l,h⟩:=h
  exact Audit.Bounds.probes a b q l h

theorem small_select_probes (r c : Nat) (h : c≤3 ∨ r≤2) :
    5*r*c≤37*r+25*c := by
  rcases h with h|h
  · have q:=Nat.mul_le_mul_left (5*r) h
    have e : 5*r*3=15*r := by
      calc
        _=(5*3)*r:=by ac_rfl
        _=_:=rfl
    rw [e] at q; omega
  · have q:=Nat.mul_le_mul_right c (Nat.mul_le_mul_left 5 h)
    omega

theorem single_select_probes (r c cmp scans : Nat) (trace : Trace r c cmp scans) :
    2*cmp+scans≤37*r+25*c := by
  have e:=Audit.linear trace
  omega

structure SelectCharge where
  rows : Nat
  cols : Nat
  probes : Nat
deriving DecidableEq, Repr

def SelectCharge.ok (s : SelectCharge) := s.probes≤37*s.rows+25*s.cols

theorem combined_select_charge (ss : List SelectCharge) (h : ∀ s∈ss,s.ok) :
    (ss.map SelectCharge.probes).sum≤37*(ss.map SelectCharge.rows).sum+25*(ss.map SelectCharge.cols).sum := by
  have e:=map_sum_mono ss SelectCharge.probes (fun s=>37*s.rows+25*s.cols) h
  rw [map_sum_add,map_sum_mul,map_sum_mul] at e
  exact e

theorem segment_select_charge (n : Nat) (ss : List SelectCharge)
    (h : ∀ s∈ss,s.ok)
    (rows : (ss.map SelectCharge.rows).sum≤908*n*n)
    (cols : (ss.map SelectCharge.cols).sum≤265356*n*(n+1)) :
    (ss.map SelectCharge.probes).sum≤6667496*n*(n+1) := by
  have e:=combined_select_charge ss h
  have r:=Nat.mul_le_mul_left 37 rows
  have c:=Nat.mul_le_mul_left 25 cols
  have r' : 37*(ss.map SelectCharge.rows).sum≤33596*(n*(n+1)) := by
    calc
      _≤37*(908*n*n):=r
      _=(37*908)*(n*n):=by ac_rfl
      _≤33596*(n*(n+1)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have c' : 25*(ss.map SelectCharge.cols).sum≤6633900*(n*(n+1)) := by
    calc
      _≤25*(265356*n*(n+1)):=c
      _=(25*265356)*(n*(n+1)):=by ac_rfl
      _=_:=rfl
  rw [Nat.mul_assoc]
  omega

#print axioms four_work_local
#print axioms small_select_probes
#print axioms single_select_probes
#print axioms combined_select_charge
#print axioms segment_select_charge

-- Imported Round2 executable selector: use its actual output rather than
-- merely postulating Trace counts. The matrix Monge condition is explicit.
structure ActualFourCall where
  A : Audit.Matrix
  p : Round2.Priority
  rows : Nat
  cols : Nat

def ActualFourCall.result (c : ActualFourCall) := Round2.selectFour c.A c.p c.rows c.cols
def ActualFourCall.charge (c : ActualFourCall) : SelectCharge := ⟨c.rows,c.cols,c.result.probes⟩

theorem actual_four_work (c : ActualFourCall) (h : Audit.Monge c.A) :
    c.charge.ok ∧ c.result.calls.length≤4*c.rows := by
  by_cases z : c.rows=0 ∨ c.cols=0
  · have e:=Round2.four_empty c.A c.p c.rows c.cols z
    unfold ActualFourCall.charge ActualFourCall.result SelectCharge.ok
    simp [e]
  · obtain ⟨_,_,count,probes⟩:=Round2.select_ok (n:=c.rows) (m:=c.cols) h c.p (by omega) (by omega)
    exact ⟨probes,count⟩

theorem actual_four_total (cs : List ActualFourCall) (h : ∀ c∈cs,Audit.Monge c.A) :
    (cs.map fun c=>c.result.probes).sum≤37*(cs.map ActualFourCall.rows).sum+25*(cs.map ActualFourCall.cols).sum := by
  have e:=combined_select_charge (cs.map ActualFourCall.charge) (fun s m=>by
    obtain ⟨c,cm,rfl⟩:=List.mem_map.mp m
    exact (actual_four_work c (h c cm)).1)
  simpa [List.map_map,Function.comp_def,ActualFourCall.charge] using e

theorem actual_four_emit_total (cs : List ActualFourCall) (h : ∀ c∈cs,Audit.Monge c.A) :
    (cs.map fun c=>c.result.calls.length).sum≤4*(cs.map ActualFourCall.rows).sum := by
  have e:=map_sum_mono cs (fun c=>c.result.calls.length) (fun c=>4*c.rows)
    (fun c m=>(actual_four_work c (h c m)).2)
  rwa [map_sum_mul] at e

#print axioms actual_four_work
#print axioms actual_four_total
#print axioms actual_four_emit_total

abbrev Ticket := Nat×Nat×Nat×Nat

def ticketRows (n : Nat) (wins : List Nat) (t : Ticket) :=
  queryRows n wins ⟨t.2.2.1,t.2.2.2,0⟩

def scaleTickets (n K : Nat) (xs : List SchedUnit) : List Ticket :=
  (scheduleRun K (budget n K) xs).blocks.flatMap fun b=>
    (List.range' K (spanWidth n K)).map fun k=>(K,k,b.first,b.last)

def allTickets (n : Nat) (xs : List SchedUnit) :=
  (scaleList n).flatMap fun K=>scaleTickets n K xs

theorem flatmap_weight {α β : Type} (xs : List α) (f : α→List β) (v : β→Nat) :
    ((xs.flatMap f).map v).sum=(xs.map fun x=>((f x).map v).sum).sum := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [List.flatMap_cons,Scan.Phys.sum_append,ih]

theorem sum_const (a : Nat) {α : Type} (xs : List α) :
    (xs.map (fun _=>a)).sum=a*xs.length := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,Nat.mul_add]; omega

theorem scale_ticket_length (n K : Nat) (xs : List SchedUnit) :
    (scaleTickets n K xs).length=actualSegments n K xs := by
  unfold scaleTickets actualSegments
  rw [List.length_flatMap]
  simp only [List.length_map,List.length_range']
  exact sum_const _ _

theorem all_ticket_length (n : Nat) (xs : List SchedUnit)
    (m : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n) :
    (allTickets n xs).length≤756*n := by
  unfold allTickets
  rw [List.length_flatMap]
  simp only [scale_ticket_length]
  exact actual_segments_total n xs m th

theorem scale_ticket_rows (n K : Nat) (xs : List SchedUnit) (wins : List Nat) :
    ((scaleTickets n K xs).map (ticketRows n wins)).sum=
      spanWidth n K*((scheduleRun K (budget n K) xs).blocks.map (queryRows n wins)).sum := by
  unfold scaleTickets
  rw [flatmap_weight]
  have eq : ∀ b : SchedBlock,
      (((List.range' K (spanWidth n K)).map fun k=>(K,k,b.first,b.last)).map (ticketRows n wins)).sum=
      spanWidth n K*queryRows n wins b := by
    intro b
    rw [List.map_map]
    have e : (List.range' K (spanWidth n K)).map ((ticketRows n wins) ∘ (fun k=>(K,k,b.first,b.last)))=
        (List.range' K (spanWidth n K)).map (fun _=>queryRows n wins b) := by
      apply List.map_congr_left; intro k _; rfl
    rw [e,sum_const,List.length_range',Nat.mul_comm]
  simp only [eq,map_sum_mul]

theorem all_ticket_rows (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (m : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (len : wins.length=xs.length) (ulen : xs.length≤n) (hs : wins.sum≤6*n) :
    ((allTickets n xs).map (ticketRows n wins)).sum≤908*n*n := by
  unfold allTickets
  rw [flatmap_weight]
  simp only [scale_ticket_rows]
  exact all_query_rows n xs wins m th len ulen hs

theorem erase_sum_exact {α : Type} [BEq α] [LawfulBEq α] (ys : List α) (f : α→Nat)
    (a : α) (h : a∈ys) : ((ys.erase a).map f).sum+f a=(ys.map f).sum := by
  induction ys with
  | nil=>simp at h
  | cons b ys ih =>
    by_cases e:b=a
    · subst b; simp; omega
    · have z:a∈ys := by
        rcases List.mem_cons.mp h with rfl|m
        · contradiction
        · exact m
      rw [List.erase_cons]
      have ne:(b==a)=false := by simp [e]
      rw [ne]
      simp only [Bool.false_eq_true,if_false,List.map_cons,List.sum_cons]
      have q:=ih z
      omega

theorem nodup_weight_subset {α : Type} [BEq α] [LawfulBEq α]
    (xs ys : List α) (f : α→Nat) (nd : xs.Nodup)
    (sub : ∀ x∈xs,x∈ys) : (xs.map f).sum≤(ys.map f).sum := by
  induction xs generalizing ys with
  | nil=>simp
  | cons a xs ih=>
    obtain ⟨nomem,n⟩:=List.nodup_cons.mp nd
    have mem:=sub a (by simp)
    have ss : ∀ x∈xs,x∈ys.erase a := by
      intro x m
      have ne:x≠a := by intro e; subst x; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub x (by simp [m]))
    have e:=ih (ys.erase a) n ss
    have z:=erase_sum_exact ys f a mem
    simp only [List.map_cons,List.sum_cons]
    omega

structure TicketCall where
  ticket : Ticket
  calls : List SelectCharge
deriving DecidableEq, Repr

def TicketCall.rows (t : TicketCall) := (t.calls.map SelectCharge.rows).sum
def TicketCall.cols (t : TicketCall) := (t.calls.map SelectCharge.cols).sum

def TicketCall.ok (n : Nat) (wins : List Nat) (t : TicketCall) : Prop :=
  t.rows≤ticketRows n wins t.ticket ∧ t.calls.length≤39 ∧
  ∀ c∈t.calls,c.cols≤9*(n+1) ∧ c.ok

theorem actual_ticket_calls (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (m : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (len : wins.length=xs.length) (ulen : xs.length≤n) (hs : wins.sum≤6*n)
    (cs : List TicketCall) (nd : (cs.map TicketCall.ticket).Nodup)
    (sub : ∀ c∈cs,c.ticket∈allTickets n xs) (ok : ∀ c∈cs,c.ok n wins) :
    let flat:=cs.flatMap TicketCall.calls
    (flat.map SelectCharge.rows).sum≤908*n*n ∧
      (flat.map SelectCharge.cols).sum≤265356*n*(n+1) ∧ ∀ c∈flat,c.ok := by
  have sub' : ∀ t∈cs.map TicketCall.ticket,t∈allTickets n xs := by
    intro t tm
    obtain ⟨c,cm,rfl⟩:=List.mem_map.mp tm
    exact sub c cm
  have count:=nodup_subset_le (cs.map TicketCall.ticket) (allTickets n xs) nd sub'
  rw [List.length_map] at count
  have totalCount:=all_ticket_length n xs m th
  have w:=nodup_weight_subset (cs.map TicketCall.ticket) (allTickets n xs) (ticketRows n wins) nd sub'
  rw [List.map_map] at w
  have totalRows:=all_ticket_rows n xs wins m th len ulen hs
  have row:=map_sum_mono cs TicketCall.rows (fun c=>ticketRows n wins c.ticket) (fun c m=>(ok c m).1)
  have col : ∀ c∈cs,c.cols≤39*(9*(n+1)) := by
    intro c cm
    have h:=ok c cm
    have q:=map_sum_mono c.calls SelectCharge.cols (fun _=>9*(n+1)) (fun a am=>(h.2.2 a am).1)
    rw [sum_const] at q
    have p:=Nat.mul_le_mul_left (9*(n+1)) h.2.1
    exact Nat.le_trans q (by simpa [Nat.mul_comm] using p)
  have cols:=map_sum_mono cs TicketCall.cols (fun _=>39*(9*(n+1))) col
  rw [sum_const] at cols
  have totalCol:=Nat.mul_le_mul_left (39*(9*(n+1))) (Nat.le_trans count totalCount)
  have ee : 39*(9*(n+1))*(756*n)=265356*n*(n+1) := by
    calc
      _=(39*9*756)*(n*(n+1)):=by ac_rfl
      _=_:=by simp [Nat.mul_assoc]
  rw [ee] at totalCol
  refine ⟨?_,?_,?_⟩
  · rw [flatmap_weight]
    change (cs.map TicketCall.rows).sum≤_
    exact Nat.le_trans row (Nat.le_trans w totalRows)
  · rw [flatmap_weight]
    exact Nat.le_trans cols totalCol
  · intro c m
    obtain ⟨s,sm,cm⟩:=List.mem_flatMap.mp m
    exact (ok s sm).2.2 c cm |>.2

#print axioms scale_ticket_length
#print axioms all_ticket_length
#print axioms scale_ticket_rows
#print axioms all_ticket_rows
#print axioms erase_sum_exact
#print axioms nodup_weight_subset
#print axioms actual_ticket_calls

end P2775Temporal.AFBridge