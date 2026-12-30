import FinalIntegrationPayFlow
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def probeOps (j : Job T W) (f : Bool) : Log :=
  [.test "probe" f] ++ if f then [.read "h[w]" (T.par W.robot) (W.holes (T.par W.robot)).toNat] else []

def pairRows (j : Job T W) (a : ForwardTables) (M B : Nat) (f : Bool) (x : Ticket) :=
  payments.flatMap fun r =>
    (payments.flatMap (pairFlow j a M B (probeOps j f) x r)) ++ [.meter [.test "z<=NONE" false]]

-- The two trailing vector notes are retained for erasure only.
def ticketFlow (j : Job T W) (a : ForwardTables) (M B : Nat) (f : Bool) (x : Ticket) : List Pulse :=
  let b := atTicket j x
  let i := x.2.m-1
  let y := adjust "yy" b.yf b.yo i x.1
  let bump := (List.range y.2.2.length).flatMap fun k =>
    let v := y.2.2[k]?.getD 0
    [Op.read "yy" k v,.write "yy" k (v+1)]
  let g := x.2.g
  [.raw (notes y.1),.own (adjActs .yy b.yf.length i),
   .raw (notes (bump++[.test "++x" false,.vector "yy.insert.begin" (.push y.2.2.length)])),
   .own (insertActs b.yf.length i),
   .raw (notes (adjust "gg" b.gf b.go g y.2.1).1),.own (adjActs .gg b.gf.length g),
   .raw (notes [.ticket x])] ++ pairRows j a M B f x ++
  [.meter [.test "r<=NONE" false],.raw (notes [.vector "yy" .drop,.vector "gg" .drop]),
   .own [.drop .gg (adjVec b.gf.length g),.drop .yy (extended b.yf.length i)]]

theorem ticket_flow (j : Job T W) (a : ForwardTables) (M B : Nat) (f : Bool) (x : Ticket) :
    let l := ticketFlow j a M B f x
    l.flatMap instr=payPairs j.adj W.robot W.holes a M B f x ∧
    l.flatMap owned=forkActs (atTicket j x) (x.2.m-1) x.2.g (pairTape j B x) ∧
    measured l+amount (pairTape j B x)=amount (l.flatMap owned)+
      measured (pairRows j a M B f x)+1 := by
  intro l
  have po : (pairRows j a M B f x).flatMap owned=pairTape j B x := by
    simp only [pairRows,pairTape,List.flatMap_assoc,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,owned,List.nil_append,List.append_nil,(pair_flow ..).2]
  refine ⟨?_,?_,?_⟩
  · simp only [l,ticketFlow,pairRows,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.flatMap_assoc,instr,List.nil_append,List.append_nil,(pair_flow ..).1]
    simp only [payPairs,both,notes,List.map_append,List.append_assoc,atTicket,actualBins,probeOps]
    rfl
  · simp only [l,ticketFlow,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      owned,po,List.nil_append,List.append_nil,forkActs,List.append_assoc]
  · simp only [l,ticketFlow,measured_cat,measured_cons,units,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,owned,po,List.nil_append,List.append_nil,amount_append,
      show measured []=0 by rfl,List.length_cons,List.length_nil]
    omega
#print axioms ticket_flow

theorem measured_many {α : Type} (l : List α) (f : α → List Pulse) (g : α → Nat)
    (c : Nat) (h : ∀ x∈l, measured (f x)≤4*g x+c) :
    measured (l.flatMap f)≤4*(l.map g).sum+l.length*c := by
  induction l with
  | nil => simp [measured]
  | cons x xs ih =>
    have p := h x (.head _)
    have q := ih fun y m => h y (.tail _ m)
    rw [List.flatMap_cons,measured_cat,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,
      Nat.one_mul]
    omega
#print axioms measured_many

theorem width_source (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    entryWidth j a=initWidth T W.robot W.holes := by
  have len := (j.adj.base_perm j.vs j.ns j.ha).length_eq
  rw [List.length_append,List.length_map] at len
  change (j.adj.sideDepths W.holes W.robot).length+1=(rearPoints T W.robot W.holes).length at len
  rw [entryWidth,u.counts,len]; rfl
#print axioms width_source

theorem ticket_debit (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) (f : Bool) {x : Ticket} (mem : x∈tickets j) (paid : x.1≤B) :
    let l := ticketFlow j a (entryWidth j a) B f x
    l.flatMap owned=ticketTape j B x ∧
    measured l≤ticketCharge j B x+4*paidPairs j a B x := by
  intro l
  obtain ⟨_,own,bill⟩ := ticket_flow j a (entryWidth j a) B f x
  rw [← show ticketTape j B x=_ from (if_neg (Nat.not_lt.mpr paid) :
    ticketTape j B x=forkActs (atTicket j x) (x.2.m-1) x.2.g (pairTape j B x))] at own
  rw [own] at bill
  obtain ⟨_,_,_,_,_,eq,_⟩ := ticket_scope j u B mem paid
  have e : measured (pairRows j a (entryWidth j a) B f x)≤4*paidPairs j a B x+5 := by
    rw [width_source j u,paidPairs,if_neg (Nat.not_lt.mpr paid)]
    unfold pairRows
    apply measured_many _ _ _ 1
    intro r _
    rw [measured_cat]
    have h := measured_many payments (pairFlow j a (initWidth T W.robot W.holes) B (probeOps j f) x r)
      (pairCharge j a B x r) 0 (fun z _ => pair_debit j a B (probeOps j f) x r z)
    rw [Nat.mul_zero,Nat.add_zero] at h
    exact Nat.add_le_add_right h 1
  unfold l
  exact ⟨own,by omega⟩
#print axioms ticket_debit

def sectionFlow (j : Job T W) (a : ForwardTables) (M B : Nat) : Section → List Pulse
  | .raw c => [.raw c]
  | .call f x => ticketFlow j a M B f x

theorem section_flow (j : Job T W) (a : ForwardTables) (M B : Nat) (s : Section) :
    (sectionFlow j a M B s).flatMap instr=eraseSection j a M B s := by
  cases s with
  | raw c => exact List.append_nil _
  | call f x => exact (ticket_flow ..).1
#print axioms section_flow

def paySpent (j : Job T W) (a : ForwardTables) (B : Nat) :=
  let M := entryWidth j a
  measured ((sections j a M B).flatMap (sectionFlow j a M B))

def payLimit (j : Job T W) (a : ForwardTables) (B : Nat) (x : Ticket) :=
  ticketCharge j B x+4*paidPairs j a B x

theorem sections_measured (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) :
    let M := entryWidth j a
    let l := (sections j a M B).flatMap (sectionFlow j a M B)
    l.flatMap owned=((tickets j).filter (fun x => decide (x.1≤B))).flatMap (ticketTape j B) ∧
    paySpent j a B≤((tickets j).map (payLimit j a B)).sum := by
  intro M l
  have aux (c : List Section) (h : ∀ x∈c.flatMap launched, x∈tickets j ∧ x.1≤B) :
      (c.flatMap (sectionFlow j a M B)).flatMap owned=(c.flatMap launched).flatMap (ticketTape j B) ∧
      measured (c.flatMap (sectionFlow j a M B))≤((c.flatMap launched).map (payLimit j a B)).sum := by
    induction c with
    | nil => exact ⟨rfl,Nat.le_refl 0⟩
    | cons s c ih =>
      rw [List.flatMap_cons] at h
      obtain ⟨eq,le⟩ := ih fun x m => h x (List.mem_append_right _ m)
      rw [List.flatMap_cons,List.flatMap_append,eq,measured_cat,List.flatMap_cons]
      cases s with
      | raw c =>
        simp only [sectionFlow,List.flatMap_cons,List.flatMap_nil,owned,List.nil_append,
          launched,measured_cons,units,show measured []=0 by rfl,Nat.zero_add,true_and]
        exact le
      | call f x =>
        obtain ⟨m,b⟩ := h x (List.mem_append_left _ (.head _))
        obtain ⟨o,d⟩ := ticket_debit j u B f m b
        simp only [sectionFlow,M,o,launched,List.singleton_append,List.flatMap_cons,List.map_cons,
          List.sum_cons,true_and]
        exact Nat.add_le_add d le
  have sub (xs : List Ticket) : (((xs.filter fun x => decide (x.1≤B))).map (payLimit j a B)).sum≤
      (xs.map (payLimit j a B)).sum := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      rw [List.filter_cons]; split <;> simp only [List.map_cons,List.sum_cons] <;> omega
  have e := (section_order j u B).1
  have h := aux (sections j a M B) (by
    rw [e]; intro x hx; simpa only [List.mem_filter,decide_eq_true_eq] using hx)
  rw [e] at h
  exact ⟨h.1,Nat.le_trans h.2 (sub _)⟩
#print axioms sections_measured

end P2775Temporal.Scan.FinalIntegration
