import FinalIntegrationVerifiedOwners
namespace P2775Temporal.Scan.FinalIntegration.RushOwners
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- A block is a library operation or a loop segment. The two projections
-- distinguish old model notes from actual ownership changes.
structure Block where
  code : Code
  acts : List Act

def gridBlocks (q : Grid) (a : ForwardTables) (M B : Nat) (es : Log)
    (xs : List (Bool × Nat)) : List Block :=
  let R := (selectRow true xs).length
  let L := (selectRow false xs).length
  ⟨notes [.calc "price+c" [q.price,q.c,q.price+q.c],
    .test ">budget" (decide (q.price+q.c>B))],[]⟩ ::
  if q.price+q.c>B then [] else
  [⟨notes (routeOps xs 0 0),[.make .ready 0,.make .locked 0] ++ fillActs xs 0 0⟩,
   ⟨notes (prefixOps "A" q.ready),prefixActs .A R⟩,
   ⟨notes (prefixOps "L" q.locked),prefixActs .L L⟩,
   ⟨loop "a<len(A)" (outer q M B) (fun k =>
      loop "l<len(L)" (inner q a M B k) (fun l =>
        notes es ++ offer M (a.count holes 1) B (q.item k l)) q.ls) q.as,[]⟩,
   ⟨[],[.drop .L (Phys.fresh 1 L),.drop .A (Phys.fresh 1 R),
     .drop .locked (binVec L),.drop .ready (binVec R)]⟩]

theorem grid_exact (q : Grid) (a : ForwardTables) (M B : Nat) (es : Log)
    (xs : List (Bool × Nat)) :
    (gridBlocks q a M B es xs).flatMap Block.code=grid q a M B es (routeOps xs 0 0) ∧
    (gridBlocks q a M B es xs).flatMap Block.acts=
      if q.price+q.c>B then [] else gridActs xs := by
  by_cases h : q.price+q.c>B <;>
    simp [gridBlocks,grid,gridActs,h,notes,List.append_assoc]
#print axioms grid_exact

def pairBlocks (j : Job T W) (a : ForwardTables) (M B : Nat) (x : Ticket)
    (es : Log) (r z : Pay) : List Block :=
  let v := actualBins j x
  let d := x.2.h-1
  ⟨notes (firstGuard j x r z).1,[]⟩ ::
  if (firstGuard j x r z).2 then
    ⟨notes (fitsTest v r z).1,[]⟩ ::
    if (fitsTest v r z).2 then
      ⟨notes (price v d x.2.base r z).1,[]⟩ ::
        gridBlocks (observedGrid j x r z) a M B es (route v d r z)
    else []
  else []

theorem pair_exact (j : Job T W) (a : ForwardTables) (M B : Nat) (x : Ticket)
    (es : Log) (r z : Pay) :
    (pairBlocks j a M B x es r z).flatMap Block.code=
      TraceFinal.payment a M B (atTicket j x).sizeG (j.adj.otherSize W.holes W.robot x.2.y (x.2.h-1))
        (x.2.h-1) x.2.base (actualBins j x) r z x.2.need es ∧
    (pairBlocks j a M B x es r z).flatMap Block.acts=paymentActs j B x r z := by
  unfold pairBlocks TraceFinal.payment paymentActs firstGuard
  dsimp only
  split
  · split
    · simp only [List.flatMap_cons,(grid_exact ..).1,(grid_exact ..).2,List.nil_append]
      simp only [observedGrid,routed,and_self]
    · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
#print axioms pair_exact

def payBlocks (j : Job T W) (a : ForwardTables) (M B : Nat) (f : Bool) (x : Ticket) :
    List Block :=
  let b := atTicket j x
  let i := x.2.m-1
  let g := x.2.g
  let es : Log := [.test "probe" f] ++
    if f then [.read "h[w]" (T.par W.robot) (W.holes (T.par W.robot)).toNat] else []
  [⟨notes ((both b x.2.m g x.1).1++[.ticket x]),
    adjActs .yy b.yf.length i ++ insertActs b.yf.length i ++ adjActs .gg b.gf.length g⟩] ++
  (payments.flatMap fun r =>
    payments.flatMap (pairBlocks j a M B x es r) ++ [⟨notes [.test "z<=NONE" false],[]⟩]) ++
  [⟨notes [.test "r<=NONE" false],[]⟩,
   ⟨notes [.vector "yy" .drop,.vector "gg" .drop],
      [.drop .gg (adjVec b.gf.length g),.drop .yy (extended b.yf.length i)]⟩]

theorem pay_exact (j : Job T W) (a : ForwardTables) (M B : Nat) (f : Bool) (x : Ticket) :
    (payBlocks j a M B f x).flatMap Block.code=payPairs j.adj W.robot W.holes a M B f x ∧
    (payBlocks j a M B f x).flatMap Block.acts=
      forkActs (atTicket j x) (x.2.m-1) x.2.g (pairTape j B x) := by
  simp only [payBlocks,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.flatMap_assoc,(pair_exact ..).1,(pair_exact ..).2,List.append_nil,List.nil_append,
    List.append_assoc,payPairs,pairTape,forkActs]
  exact ⟨rfl,trivial⟩
#print axioms pay_exact

theorem cut_pay (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) (p q : List Section) (f : Bool) (x : Ticket)
    (e : sections j a (entryWidth j a) B=p++.call f x::q) :
    let M := entryWidth j a
    let blocks := payBlocks j a M B f x
    let start := issue M (p.flatMap (eraseSection j a M B)) (fun _ => infCost)
    (∃ h t : Log, h.length=4 ∧ (entries j.adj W.robot W.holes a B).1=
      h++start.1++(issue M (blocks.flatMap Block.code) start.2).1++t) ∧
    blocks.flatMap Block.acts=ticketTape j B x ∧
    ∃ site K, here j a site ∧ branchSpace T.vertices.length+K≤localCells j a site ∧
      Scope K [] (blocks.flatMap Block.acts) [] := by
  intro M blocks start
  obtain ⟨m,b,eq⟩ := section_cut j u B p q f x e
  obtain ⟨s,K,h,l,r,_⟩ := ticket_scope j u B m b
  have y : blocks.flatMap Block.acts=ticketTape j B x := by
    rw [ticketTape,if_neg (Nat.not_lt.mpr b)]; exact (pay_exact ..).2
  rw [y,(pay_exact ..).1]
  exact ⟨eq,rfl,s,K,h,l,r⟩
#print axioms cut_pay

end P2775Temporal.Scan.FinalIntegration.RushOwners
