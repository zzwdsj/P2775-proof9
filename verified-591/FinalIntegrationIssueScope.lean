import FinalIntegrationGridScope
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 220000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- A continuation is entered exactly after both m guards. The code on
-- the two sides of the boundary is issued against one evolving init.
inductive Section where
  | raw (c : Code)
  | call (probe : Bool) (x : Ticket)

def eraseSection (j : Job T W) (a : ForwardTables) (M B : Nat) : Section → Code
  | .raw c => c
  | .call f x => payPairs j.adj W.robot W.holes a M B f x

def launched : Section → List Ticket
  | .raw _ => []
  | .call _ x => [x]

def mSection (f : Fork) (B m : Nat) : List Section :=
  .raw (mCode f B (fun _ => []) m) ::
    (((issued (f,m)).filter fun x => decide (x.1≤B)).map (Section.call f.probe))

theorem m_section (j : Job T W) (a : ForwardTables) (M B : Nat) (f : Fork) (m : Nat) :
    (mSection f B m).flatMap (eraseSection j a M B)=
      mCode f B (payPairs j.adj W.robot W.holes a M B f.probe) m ∧
    (mSection f B m).flatMap launched=((issued (f,m)).filter fun x => decide (x.1≤B)) := by
  by_cases h : (mTest f m).2=true <;> by_cases p : f.walk+((m:Int)-f.b.y0).natAbs>B <;>
    simp [mSection,issued,h,mCode,candidate,eraseSection,launched,p,List.filter_cons,
      show (f.walk+((m:Int)-f.b.y0).natAbs≤B) ↔ ¬f.walk+((m:Int)-f.b.y0).natAbs>B from
        by omega]
#print axioms m_section

def eventSections (j : Job T W) (B : Nat) (e : Event) : List Section :=
  .raw (compile j (fun _ => []) e) ::
  match selected false e with
  | none => []
  | some z =>
    let f := forkFor j.adj W.robot W.holes z
    [.raw (notes [.calc "y0" [f.b.yf.length,f.b.bit.toNat,f.b.y0]])] ++
      (List.range' 1 f.b.sizeY).flatMap (mSection f B) ++
      [.raw (notes [.test "m<=size+1" false])]

theorem event_sections (j : Job T W) (a : ForwardTables) (M B : Nat) (l : List Event) :
    let c := l.flatMap (eventSections j B)
    c.flatMap (eraseSection j a M B)=l.flatMap (compile j (atSeed j.adj W.robot W.holes a M B)) ∧
    c.flatMap launched=(((l.filterMap (selected false)).flatMap (tested j)).flatMap
      fun t => (issued t).filter fun x => decide (x.1≤B)) := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons e l ih =>
    simp only [List.flatMap_cons,List.flatMap_append,ih]
    cases e with
    | note es => simp [eventSections,eraseSection,compile,launched,selected]
    | emplace z f =>
      cases f
      · simp [eventSections,eraseSection,compile,launched,selected]
      · simp only [eventSections,selected,Bool.or_true,if_true,List.flatMap_cons,
          List.flatMap_append,List.flatMap_nil,List.flatMap_assoc,eraseSection,compile,
          atSeed,TraceFinal.scan,List.filterMap_cons,launched,tested,List.flatMap_map,
          Function.comp_def,Function.comp_apply,(m_section j a M B ..).1,(m_section j a M B ..).2,
          List.nil_append,List.append_nil,List.append_assoc,true_and]
#print axioms event_sections

def sections (j : Job T W) (a : ForwardTables) (M B : Nat) :=
  .raw (direct (j.adj.sideDepths W.holes W.robot++[0]) M (a.count holes 1) B) ::
     (traceKeys j a).flatMap (eventSections j B)

def entryWidth (j : Job T W) (a : ForwardTables) :=
  min ((j.adj.sideDepths W.holes W.robot).length+1+2) (a.count targets 1)+1

theorem section_order (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) :
    let M := entryWidth j a
    let c := sections j a M B
    let code := c.flatMap (eraseSection j a M B)
    let issuedLog := issue M code (fun _ => infCost)
    c.flatMap launched=(tickets j).filter (fun x => decide (x.1≤B)) ∧
    ∃ h : Log, h.length=4 ∧ (entries j.adj W.robot W.holes a B).1=
      h++issuedLog.1++(TraceFinal.sweep M issuedLog.2 (initStates M) 0).1++
        [.vector "p" .drop,.vector "base" .drop,.vector "init" .drop] := by
  intro M c code issuedLog
  have r := event_sections j a M B (traceKeys j a)
  constructor
  · change ((traceKeys j a).flatMap (eventSections j B)).flatMap launched=_
    rw [r.2,show (traceKeys j a).filterMap (selected false)=kept j a from
      (dispatch_eq j (fun _ => []) [] _).2.2]
    exact (visits_eq j u).2.2 B
  · have eq : code=direct (j.adj.sideDepths W.holes W.robot++[0]) M (a.count holes 1) B ++
        dispatch j.adj W.robot W.holes (atSeed j.adj W.robot W.holes a M B) []
          (TraceFinal.stages j.adj W.robot W.holes a) := by
      unfold code c sections
      rw [List.flatMap_cons,r.1,(dispatched j u M B).1]
      rfl
    unfold issuedLog
    rw [eq]
    let base := j.adj.sideDepths W.holes W.robot++[0]
    exact ⟨[.read "line" 1 (T.par W.robot),.read "tasks" 1 (a.count targets 1),
      .calc "H M init" [base.length,M,6*M,6*M*M],.vector "init" (.make (6*M*M))],rfl,rfl⟩
#print axioms section_order

theorem section_cut (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) (p q : List Section) (f : Bool) (x : Ticket)
    (e : sections j a (entryWidth j a) B=p++.call f x::q) :
    let M := entryWidth j a
    let start := issue M (p.flatMap (eraseSection j a M B)) (fun _ => infCost)
    let pay := payPairs j.adj W.robot W.holes a M B f x
    x∈tickets j ∧ x.1≤B ∧
    ∃ h t : Log, h.length=4 ∧ (entries j.adj W.robot W.holes a B).1=
      h++start.1++(issue M pay start.2).1++t := by
  intro M start pay
  obtain ⟨h,y,hy,z⟩ := section_order j u B
  rw [e,List.flatMap_append,List.flatMap_cons] at h z
  have m := List.mem_filter.mp (show x∈(tickets j).filter (fun x => decide (x.1≤B)) by
    rw [← h]; simp [launched])
  rw [issue_split,issue_split M (eraseSection ..)] at z
  refine ⟨m.1,of_decide_eq_true m.2,y,?_⟩
  rw [z]
  simp only [pre,eraseSection,start,pay,M,List.append_assoc]
  exact ⟨_,hy,rfl⟩
#print axioms section_cut

end P2775Temporal.Scan.FinalIntegration
