import AFInboxWrites
namespace P2775Temporal.AFBridge

inductive SitePlan (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (len:wins.length=xs.length) : Nat→List SiteArgs→Prop
  | nil (i : Nat) : SitePlan n xs wins len i []
  | cons {i : Nat} {a : SiteArgs} {as : List SiteArgs}
      (hi:i<xs.length) (P:a.P=(siteWidths n xs wins)[i]'(by simp [siteWidths,List.length_zipWith,len]; exact hi))
      (good:a.good n) (w:a.J+a.r≤xs[i].w)
      (tail:SitePlan n xs wins len (i+1) as) :
      SitePlan n xs wins len i (a::as)

def stageRecord (n : Nat) (xs : List SchedUnit) (wins : List Nat) (sel : SelectorRule)
    (i : Nat) (a : SiteArgs) (f q : List Label) : StageEvent :=
  let fs:=keptStage n xs wins i f q
  ⟨i,fs,siteGroups a fs sel,siteAfter a fs sel⟩

def runCausal (n : Nat) (xs : List SchedUnit) (wins : List Nat) (sel : SelectorRule)
    (geometry : Ticket→TicketGeometry) :
    Nat→List SiteArgs→List Label→List Bridge.Write→List (StageEvent×List Label)
  | _,[],_,_=>[]
  | i,a::as,f,ws=>
    let q:=readInbox ws i
    let e:=stageRecord n xs wins sel i a f q
    let next:=computedWrites n xs [e] geometry
    (e,q)::runCausal n xs wins sel geometry (i+1) as e.out (ws++next)

def writesCap (n : Nat) (ws : List Bridge.Write) :=
  ∀ w∈ws,Valid (decodeWrite w).v ∧ key (decodeWrite w).v≤(n:Int) ∧ (decodeWrite w).v.b≤(n:Int)

theorem all_writes_cap {n : Nat} {xs : List SchedUnit} {wins : List Nat} {geometry : Ticket→TicketGeometry}
    (e : StageEvent) (ec:trimCap n e.kept) (word:∀ v∈e.kept,Bridge.Word v.c)
    (geom:∀ t∈allTickets n xs,(geometry t).good n wins t)
    (capacity:∀ t∈allTickets n xs,∀ i,1≤i→i≤(geometry t).slice.R→
        (geometry t).slice.holes i≤(n:Int) ∧ (geometry t).slice.tasks i≤(n:Int))
    (last:∀ t∈allTickets n xs,∀ d:Int,0≤d→(geometry t).template.park.last d≤d) :
    writesCap n (computedWrites n xs [e] geometry) ∧
      ∀ w∈computedWrites n xs [e] geometry,e.index<w.dst := by
  have both:∀ w∈computedWrites n xs [e] geometry,(Valid (decodeWrite w).v ∧
      key (decodeWrite w).v≤(n:Int) ∧ (decodeWrite w).v.b≤(n:Int)) ∧ e.index<w.dst := by
    intro w wm
    obtain ⟨t,tm,m⟩:=List.mem_flatMap.mp wm
    have h:=(actual_propagate_iff n xs (activeTicket n xs [e]) t).mp tm
    have p:∀ v∈ticketInput n xs [e] t,Valid v.v ∧ key v.v=(t.2.1:Int) ∧ Bridge.Word v.c := by
      intro v vm
      obtain ⟨z,zm,eq,m,tf⟩:=(ticket_input_member n xs [e] t v).mp vm
      simp at zm; subst z
      unfold ticketFilter at tf
      simp only [Bool.and_eq_true,decide_eq_true_eq] at tf
      exact ⟨(ec v m).1,tf.1.1,word v m⟩
    have a:=ticket_write_cap_future n xs wins [e] geometry t (geom t h.1) (by omega)
        (fun v vm=>⟨(p v vm).1,(p v vm).2.1⟩) (fun v vm=>(p v vm).2.2)
        (capacity t h.1) (last t h.1) w m
    obtain ⟨z,zm,eq⟩:=active_has_event n xs [e] t h.2.2
    simp at zm; subst z
    exact ⟨a.1,by omega⟩
  exact ⟨fun w m=>(both w m).1,fun w m=>(both w m).2⟩

theorem read_inbox_cap (n : Nat) (ws : List Bridge.Write) (h:writesCap n ws) (i : Nat) :
    trimCap n (readInbox ws i) := by
  intro v vm
  obtain ⟨w,wm,_,rfl⟩:=(inbox_members ws i v).mp vm
  exact h w wm

theorem run_causal_ok (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (len:wins.length=xs.length) (sel : SelectorRule) (geometry : Ticket→TicketGeometry)
    (geom:∀ t∈allTickets n xs,(geometry t).good n wins t)
    (capacity:∀ t∈allTickets n xs,∀ i,1≤i→i≤(geometry t).slice.R→
        (geometry t).slice.holes i≤(n:Int) ∧ (geometry t).slice.tasks i≤(n:Int))
    (last:∀ t∈allTickets n xs,∀ d:Int,0≤d→(geometry t).template.park.last d≤d)
    (i : Nat) (as : List SiteArgs) (h:SitePlan n xs wins len i as)
    (f : List Label) (cap:trimCap n f) (ws : List Bridge.Write) (wc:writesCap n ws)
    (word:∀ p∈runCausal n xs wins sel geometry i as f ws,∀ v∈p.1.kept,Bridge.Word v.c) :
    let result:=runCausal n xs wins sel geometry i as f ws
    SiteSchedule n xs wins len i as (result.map Prod.snd) ∧
    runSites n xs wins sel i as (result.map Prod.snd) f=result.map Prod.fst := by
  induction h generalizing f ws with
  | nil=>exact ⟨SiteSchedule.nil _,rfl⟩
  | @cons i a as hi P good w tail ih=>
    let q:=readInbox ws i
    let e:=stageRecord n xs wins sel i a f q
    let next:=computedWrites n xs [e] geometry
    let rest:=runCausal n xs wins sel geometry (i+1) as e.out (ws++next)
    have qc:=read_inbox_cap n ws wc i
    have fc:=actual_stage_ok n xs wins i hi len f q cap qc a P good sel
    have kc:trimCap n e.kept := by
      intro v vm
      exact pre_stage_cap n i f q cap qc v (List.mem_filter.mp vm).1
    have new:=all_writes_cap (wins:=wins) (geometry:=geometry) e kc
      (word (e,q) (by change (e,q)∈(e,q)::rest; simp)) geom capacity last
    have nc:writesCap n (ws++next) := by
      intro w m;rcases List.mem_append.mp m with p|p
      · exact wc w p
      · exact new.1 w p
    have ecap:trimCap n e.out:=fc.2
    have cont:=ih e.out ecap (ws++next) nc (fun p m=>word p (by change p∈(e,q)::rest; exact List.mem_cons.mpr (Or.inr m)))
    change SiteSchedule n xs wins len i (a::as) (q::rest.map Prod.snd) ∧
      e::runSites n xs wins sel (i+1) as (rest.map Prod.snd) e.out=e::rest.map Prod.fst
    exact ⟨SiteSchedule.cons hi P good w qc cont.1,congrArg (List.cons e) cont.2⟩

#print axioms all_writes_cap
#print axioms read_inbox_cap
#print axioms run_causal_ok

open Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

set_option maxHeartbeats 1800000 in
theorem full_charge_causal_tickets (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (n : Nat) (ne:n=T.vertices.length)
    (xs : List SchedUnit) (wins : List Nat) (len:wins.length=xs.length)
    (mass : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (ulen:xs.length≤n) (win:wins.sum≤6*n) (pos:∀ u∈xs,1≤u.w)
    (actual:xs.map SchedUnit.T=thresholds n (xs.map SchedUnit.w))
    (as : List SiteArgs) (h:SitePlan n xs wins len 0 as)
    (r H holes tasks : Nat) (hr:H≤r) (hn:holes≤n) (tn:tasks≤n)
    (fee : Label→Int) (pref : Int→Int) (sel : SelectorRule) (bound:selectorBound sel)
    (geometry : Ticket→TicketGeometry)
    (geom:∀ t∈allTickets n xs,(geometry t).good n wins t)
    (capacity:∀ t∈allTickets n xs,∀ i,1≤i→i≤(geometry t).slice.R→
      (geometry t).slice.holes i≤(n:Int) ∧ (geometry t).slice.tasks i≤(n:Int))
    (last:∀ t∈allTickets n xs,∀ d:Int,0≤d→(geometry t).template.park.last d≤d)
    (word:∀ p∈runCausal n xs wins sel geometry 0 as
      (initialAfter (wholeFastLabels G s A) r H holes tasks fee pref sel) [],
      ∀ v∈p.1.kept,Bridge.Word v.c) :
    let f:=initialAfter (wholeFastLabels G s A) r H holes tasks fee pref sel
    let events:=(runCausal n xs wins sel geometry 0 as f []).map Prod.fst
    let cs:=geometryCalls n xs events geometry
    let input:=(events.map fun e=>e.kept.length).sum
    let rows:=(events.map fun e=>e.groups.rowBill).sum+9*(n+1)*(n+1)
    let init:=(wholeFastLabels G s A).length
    let ord:=makeOrdinaryLedger n input rows init
    entranceFullCharge G s A+mainCharge n xs wins ord (cs.flatMap TicketCall.calls)≤50000000*(n+3)*(n+3) := by
  let f:=initialAfter (wholeFastLabels G s A) r H holes tasks fee pref sel
  let result:=runCausal n xs wins sel geometry 0 as f []
  have cap:trimCap n f := (initial_after_bounds G vs va n ne r H holes tasks hr hn tn fee pref sel bound).1
  have e:=run_causal_ok n xs wins len sel geometry geom capacity last 0 as h f cap [] (by simp [writesCap]) word
  have q:∀ v∈runSites n xs wins sel 0 as (result.map Prod.snd) f,∀ l∈v.kept,Bridge.Word l.c := by
    intro v vm l lm
    rw [e.2] at vm
    obtain ⟨p,pm,rfl⟩:=List.mem_map.mp vm
    exact word p pm l lm
  have z:=full_charge_actual_tickets G vs ns va ha n ne xs wins len mass th ulen win pos actual
    as (result.map Prod.snd) e.1 r H holes tasks hr hn tn fee pref sel bound geometry geom q
  let es:=runSites n xs wins sel 0 as (result.map Prod.snd) f
  let F:=fun (ev : List StageEvent)=>entranceFullCharge G s A+mainCharge n xs wins
    (makeOrdinaryLedger n (ev.map fun e=>e.kept.length).sum ((ev.map fun e=>e.groups.rowBill).sum+9*(n+1)*(n+1)) (wholeFastLabels G s A).length)
    ((geometryCalls n xs ev geometry).flatMap TicketCall.calls)≤50000000*(n+3)*(n+3)
  change F es at z
  change F (result.map Prod.fst)
  have ec:es=result.map Prod.fst := e.2
  rw [←ec]
  exact z

#print axioms full_charge_causal_tickets

end P2775Temporal.AFBridge