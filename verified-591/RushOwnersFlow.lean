import RushOwnersPayment
namespace P2775Temporal.Scan.FinalIntegration.RushOwners
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

inductive Piece where
  | work (b : Block)
  | nodes (i : Invocation) (xs : List NodeOp)
  | gatherAt (name : String) (u : Nat) (skip : Option Nat)
  | enterY (z : Seed)
  | leaveY (z : Seed)

def code (j : Job T W) : Piece → Code
  | .work b => b.code
  | .gatherAt name u skip => notes (collectRoots j.adj W.holes name u skip)
  | _ => []

def acts : Piece → List Act
  | .work b => b.acts
  | _ => []

def nodes (i : Invocation) : Piece → List NodeOp
  | .nodes k xs => if k=i then xs else []
  | _ => []

def decorate (j : Job T W) (a : ForwardTables) (M B : Nat) : Section → List Piece
  | .raw c => [.work ⟨c,[]⟩]
  | .call f x => (payBlocks j a M B f x).map Piece.work

def actualTape (j : Job T W) (B : Nat) (x : Ticket) :=
  forkActs (atTicket j x) (x.2.m-1) x.2.g (pairTape j B x)

theorem decor (j : Job T W) (a : ForwardTables) (M B : Nat) (i : Invocation) (ss : List Section) :
    let bs := ss.flatMap (decorate j a M B)
    bs.flatMap (code j)=ss.flatMap (eraseSection j a M B) ∧
    bs.flatMap acts=(ss.flatMap launched).flatMap (actualTape j B) ∧
    bs.flatMap (nodes i)=[] := by
  induction ss with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons s ss ih =>
    cases s with
    | raw c => simpa [decorate,code,acts,nodes,launched,eraseSection] using
        And.intro (congrArg (c ++ ·) ih.1) ih.2
    | call f x =>
      have no (l : List Block) : (l.map Piece.work).flatMap (nodes i)=[] := by
        induction l <;> simp_all only [List.map_nil,List.map_cons,List.flatMap_nil,
          List.flatMap_cons,nodes,List.nil_append]
      simp only [List.flatMap_cons,List.flatMap_append,decorate,no,ih.1,ih.2.1,ih.2.2,
        List.flatMap_map,Function.comp_def,code,acts,launched,eraseSection,
        List.singleton_append,List.nil_append,(pay_exact ..).1,(pay_exact ..).2,actualTape,and_self]
#print axioms decor

-- Each attempted insertion is strictly between inner.order and peer collection.
-- An accepted node survives through all m sections, including the last one.
def before (j : Job T W) (p : List Event) : Event → List Piece
  | .note l => [.work ⟨notes l,[]⟩]
  | .emplace z b =>
    let v := seedVectors j z
    [.enterY z,.gatherAt "inner" (tip z) none,.nodes (invocation z) (nodeBlock j p z b),
      .work ⟨notes [.key (invocation z) v.bit v.yo v.yf b],[]⟩] ++
    if b then [.gatherAt "peer" ((invocation z).center W.robot) (some (tip z))] else []

def after (p l : List Event) : Event → List Piece
  | .note _ => []
  | .emplace z b =>
    let i := invocation z
    [.leaveY z] ++ if (scopeSeeds i l).isEmpty then
      [.nodes i ((inScope i (p++[.emplace z b])).map NodeOp.free)] else []

def middle (j : Job T W) (a : ForwardTables) (M B : Nat) (e : Event) :=
  (eventSections j B e).tail.flatMap (decorate j a M B)

def flow (j : Job T W) (a : ForwardTables) (M B : Nat) (p : List Event) :
    List Event → List Piece
  | [] => []
  | e::l => before j p e ++ middle j a M B e ++ after p l e ++ flow j a M B (p++[e]) l

theorem outside (j : Job T W) (p l : List Event) (e : Event) :
    (before j p e).flatMap (code j)=compile j (fun _ => []) e ∧
    (after p l e).flatMap (code j)=[] ∧
    (before j p e).flatMap acts=[] ∧ (after p l e).flatMap acts=[] := by
  cases e with
  | note => simp [before,after,code,compile,acts]
  | emplace z b =>
    cases b <;> cases h : (scopeSeeds (invocation z) l).isEmpty <;>
      simp [before,after,code,compile,acts,h,notes,List.append_assoc]
#print axioms outside

theorem flow_exact (j : Job T W) (a : ForwardTables) (M B : Nat) (p l : List Event) :
    let bs := flow j a M B p l
    let ss := l.flatMap (eventSections j B)
    bs.flatMap (code j)=ss.flatMap (eraseSection j a M B) ∧
    bs.flatMap acts=(ss.flatMap launched).flatMap (actualTape j B) := by
  induction l generalizing p with
  | nil => exact ⟨rfl,rfl⟩
  | cons e l ih =>
    have r := outside j p l e
    have d := decor j a M B .child (eventSections j B e).tail
    have recu := ih (p++[e])
    have eq : eventSections j B e=.raw (compile j (fun _ => []) e)::(eventSections j B e).tail :=
      rfl
    rw [flow,List.flatMap_cons (f:=eventSections j B),eq]
    simp only [List.flatMap_append,List.cons_append,List.flatMap_cons,middle,r.1,r.2.1,r.2.2.1,
      r.2.2.2,d.1,d.2.1,recu.1,recu.2,List.nil_append,List.append_nil,List.append_assoc,
      launched,eraseSection,and_self]
#print axioms flow_exact

theorem flow_nodes (j : Job T W) (a : ForwardTables) (M B : Nat) (i : Invocation)
    (p l : List Event) :
    let ns := (flow j a M B p l).flatMap (nodes i)
    (ns ++ (if (scopeSeeds i l).isEmpty then (inScope i p).map NodeOp.free else []))=
      nodeTape j i p l ∧ ((scopeSeeds i l).isEmpty=true → ns=[]) := by
  induction l generalizing p with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons e l ih =>
    have d : (middle j a M B e).flatMap (nodes i)=[] := (decor j a M B i _).2.2
    have r := ih (p++[e])
    simp only [flow,List.flatMap_append,d,List.append_nil]
    cases e with
    | note es =>
      have eq : inScope i (p++[.note es])=inScope i p := by simp [inScope,selected]
      rw [eq] at r
      exact r
    | emplace z b =>
      by_cases h : invocation z=i
      · subst i
        have se : scopeSeeds (invocation z) (.emplace z b::l)=z::scopeSeeds (invocation z) l := by
          cases b <;> simp [scopeSeeds,selected]
        rw [se]
        cases g : (scopeSeeds (invocation z) l).isEmpty with
        | false =>
          simp only [g,Bool.false_eq_true,if_false,List.append_nil] at r
          cases b <;> simp only [after,g] <;> simp [before,nodes,nodeTape,List.append_assoc,r.1]
        | true =>
          have t := r.2 g
          simp only [t,if_pos g,List.nil_append] at r
          cases b <;> simp only [after,g] <;> simp [before,nodes,nodeTape,List.append_assoc,r.1,t]
      · have eq : inScope i (p++[.emplace z b])=inScope i p := by
          cases b <;> simp [inScope,selected,h]
        rw [eq] at r
        have se : scopeSeeds i (.emplace z b::l)=scopeSeeds i l := by
          cases b <;> simp [scopeSeeds,selected,h]
        rw [se]
        cases b <;> cases g : (scopeSeeds (invocation z) l).isEmpty <;>
          simp only [after,g] <;> simpa [before,nodes,h,nodeTape] using r
#print axioms flow_nodes

end P2775Temporal.Scan.FinalIntegration.RushOwners
