import FinalIntegrationVerifiedOwners
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- A block carries instructions, or an ownership transition, never a budget.
inductive Pulse where
  | raw (c : Code)
  | meter (l : Log)
  | own (l : List Act)
  | nodes (i : Invocation) (l : List NodeOp)
  | enter (role : String) (size : Nat)
  | leave (role : String)

def instr : Pulse → Code
  | .raw c => c
  | .meter l => notes l
  | _ => []

def owned : Pulse → List Act
  | .own l => l
  | _ => []

def units : Pulse → Nat
  | .meter l => l.length
  | .own l => amount l
  | _ => 0

def measured (ps : List Pulse) := (ps.map units).sum

theorem measured_cat (l r : List Pulse) : measured (l++r)=measured l+measured r := by
  rw [measured,List.map_append,sum_append]; rfl
#print axioms measured_cat

-- Each successful route iteration constructs precisely one element.
def routeFlow : List (Bool × Nat) → Nat → Nat → List Pulse
  | [],_,_ => []
  | (true,x)::xs,i,k =>
    .raw (notes [.calc "ready.value" [x],.vector "ready" (.push i)]) ::
    .own [.append .ready (binVec i) 1] :: routeFlow xs (i+1) k
  | (false,x)::xs,i,k =>
    .raw (notes [.calc "locked.value" [x],.vector "locked" (.push k)]) ::
    .own [.append .locked (binVec k) 1] :: routeFlow xs i (k+1)

theorem route_flow (xs : List (Bool × Nat)) (i k : Nat) :
    (routeFlow xs i k).flatMap instr=notes (routeOps xs i k) ∧
    (routeFlow xs i k).flatMap owned=fillActs xs i k ∧
    measured (routeFlow xs i k)=amount (fillActs xs i k) := by
  induction xs generalizing i k with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨b,x⟩ := x
    cases b <;> simp only [routeFlow,routeOps,fillActs,List.flatMap_cons,instr,owned,
      (ih ..).1,(ih ..).2.1,List.nil_append,notes,List.map_append,Bool.false_eq_true,if_true,if_false] <;>
      simp only [measured,amount,List.map_cons,List.sum_cons,units,List.map_nil,List.sum_nil,
        Nat.zero_add,Nat.add_zero,List.singleton_append] at ih ⊢ <;>
      simp only [(ih ..).2.2, and_self]
#print axioms route_flow

def gridFlow (q : Grid) (a : ForwardTables) (M B : Nat) (es : Log)
    (xs : List (Bool × Nat)) : List Pulse :=
  .meter [.calc "price+c" [q.price,q.c,q.price+q.c],.test ">budget" (decide (q.price+q.c>B))] ::
  if q.price+q.c>B then [] else
    [.own [.make .ready 0,.make .locked 0]] ++ routeFlow xs 0 0 ++
    [.raw (notes (prefixOps "A" q.ready)),.own (prefixActs .A q.ready.length),
     .raw (notes (prefixOps "L" q.locked)),.own (prefixActs .L q.locked.length),
     .raw (loop "a<len(A)" (outer q M B) (fun k =>
        loop "l<len(L)" (inner q a M B k) (fun l =>
          notes es ++ offer M (a.count holes 1) B (q.item k l)) q.ls) q.as),
     .own [.drop .L (Phys.fresh 1 q.locked.length),.drop .A (Phys.fresh 1 q.ready.length),
        .drop .locked (binVec q.locked.length),.drop .ready (binVec q.ready.length)]]

theorem grid_flow (q : Grid) (a : ForwardTables) (M B : Nat) (es : Log)
    (xs : List (Bool × Nat)) (hr : q.ready=selectRow true xs) (hl : q.locked=selectRow false xs) :
    let g := gridFlow q a M B es xs
    g.flatMap instr=grid q a M B es (routeOps xs 0 0) ∧
    g.flatMap owned=(if q.price+q.c>B then [] else gridActs xs) ∧
    measured g=2+amount (g.flatMap owned) := by
  intro g
  have u := route_flow xs 0 0
  unfold g gridFlow grid
  split
  · exact ⟨rfl,rfl,rfl⟩
  · simp only [List.flatMap_cons,List.flatMap_nil,List.flatMap_append,instr,owned,
      List.nil_append,List.append_nil,u.1,u.2.1]
    refine ⟨by simp only [notes,List.map_append,List.append_assoc],?_,?_⟩
    · simp only [gridActs,hr,hl,List.append_assoc,List.cons_append,List.nil_append]
    · have h := u.2.2
      unfold measured at h ⊢
      simp only [List.map_append,sum_append,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,units,amount_append,h,List.length_cons,List.length_nil,List.cons_append,
        List.nil_append]
      simp only [amount,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,List.map_append,sum_append]
      omega
#print axioms grid_flow

def pairFlow (j : Job T W) (a : ForwardTables) (M B : Nat) (es : Log) (x : Ticket)
    (r z : Pay) : List Pulse :=
  let v := actualBins j x
  let g := firstGuard j x r z
  .meter g.1 :: if g.2 then
    let h := fitsTest v r z
    .meter h.1 :: if h.2 then
      .meter (price v (x.2.h-1) x.2.base r z).1 ::
        gridFlow (observedGrid j x r z) a M B es (route v (x.2.h-1) r z)
    else []
  else []

theorem pair_flow (j : Job T W) (a : ForwardTables) (M B : Nat) (es : Log) (x : Ticket)
    (r z : Pay) :
    let l := pairFlow j a M B es x r z
    let d := x.2.h-1
    let v := actualBins j x
    l.flatMap instr=TraceFinal.payment a M B (atTicket j x).sizeG
      (j.adj.otherSize W.holes W.robot x.2.y d) d x.2.base v r z x.2.need es ∧
    l.flatMap owned=paymentActs j B x r z := by
  intro l d v
  have h := grid_flow (observedGrid j x r z) a M B es (route v d r z) rfl rfl
  have eq : observedGrid j x r z=Grid.mk (cppRow v d r z true) (cppRow v d r z false)
      (price v d x.2.base r z).2.toNat (payFront r z) x.2.need := by
    simp only [observedGrid,routed,v,d]
  simp only [l,pairFlow,TraceFinal.payment,paymentActs,firstGuard,d,v] at *
  split
  · split
    · rw [eq] at h
      simp only [List.flatMap_cons,owned,instr,List.nil_append,h.1,h.2.1,eq,and_self]
    · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
#print axioms pair_flow

theorem pay_lengths (p q d : Nat) (r z : Pay) (v : Bins) (base : Nat) :
    let k := payCounts r z
    (allowedTest p q d r z).1.length≤10 ∧ (fitsTest v r z).1.length≤4 ∧
    (price v d base r z).1.length=7+3*((v.G.take k.cg).length+
      (v.S.take k.cs).length+(v.Y.take k.cy).length) := by
  intro k
  refine ⟨?_,?_,?_⟩
  · unfold allowedTest
    dsimp only
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil] <;> decide
  · unfold fitsTest
    dsimp only
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil] <;> decide
  · have len (s : String) (l : List Nat) (i c n : Nat) :
        (accLog s false l i c n).length=3*l.length+1 := by
      induction l generalizing i c n with
      | nil => rfl
      | cons x l ih => simp only [accLog,List.length_append,List.length_cons,
          List.length_nil,Bool.false_eq_true,if_false,ih]; omega
    simp only [price,List.length_append,len,List.length_cons,List.length_nil,k]
    omega
#print axioms pay_lengths

theorem measured_cons (x : Pulse) (l : List Pulse) :
    measured (x::l)=units x+measured l := rfl
#print axioms measured_cons

theorem pair_debit (j : Job T W) (a : ForwardTables) (B : Nat) (es : Log) (x : Ticket)
    (r z : Pay) :
    measured (pairFlow j a (initWidth T W.robot W.holes) B es x r z)≤
      4*pairCharge j a B x r z := by
  let v := actualBins j x
  let q := observedGrid j x r z
  let M := initWidth T W.robot W.holes
  have g := grid_flow q a M B es (route v (x.2.h-1) r z) rfl rfl
  have u := g.2.2
  rw [g.2.1] at u
  have cost : amount (gridActs (route v (x.2.h-1) r z))=
      life 0 q.ready.length+life 0 q.locked.length+prefixFee q.ready.length+prefixFee q.locked.length := by
    have e := (grid_scope (route v (x.2.h-1) r z) [] _ (Nat.le_refl _)).2
    simpa only [prefixCharge,life_eq,debit,prefixFee] using e
  rw [apply_ite amount,cost] at u
  obtain ⟨ha,hb,hc⟩ := pay_lengths (atTicket j x).sizeG
    (j.adj.otherSize W.holes W.robot x.2.y (x.2.h-1)) (x.2.h-1) r z v x.2.base
  change (firstGuard j x r z).1.length≤10 at ha
  simp only [M,q,v] at u hb hc
  simp only [pairFlow,pairCharge,measured_cons,units]
  split
  · simp only [measured_cons,units]
    split
    · simp only [measured_cons,units,hc,u]
      simp only [amount,List.map_nil,List.sum_nil]
      split <;> omega
    · rw [show measured []=0 by rfl]; omega
  · rw [show measured []=0 by rfl]; omega
#print axioms pair_debit

end P2775Temporal.Scan.FinalIntegration
