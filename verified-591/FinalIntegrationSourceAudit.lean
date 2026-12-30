import FinalIntegrationSourceLedger
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- The outer input loop uses an explicit result of the header extraction.
-- An EOF record ends the file, not every instance.
def inputRow (I : InputTree) (W : World) (i : Nat) : List Record :=
  [.loopTest 418 true,.input (W.holes i).toNat,.input (I.g i).length,
    .birth ("g["++toString i++"] data") (I.g i).length] ++
    ((I.g i).flatMap fun v => [.loopTest 421 true,.input v]) ++ [.loopTest 421 false]

def fields : List String :=
  ["line","where","tasks","holes","taskLB","holeLB","side","rows","cur"]

def setupCase (I : InputTree) (W : World) :=
  [Record.input I.n,.input W.robot,.input I.t,.loopTest 415 true,.birth "g" I.n,.birth "h" I.n] ++
  (List.range I.n).flatMap (inputRow I W) ++ [.loopTest 418 false,.birth "Solver" 1] ++
  fields.map (fun name => Record.birth name 0)

def destroySolver := fields.reverse.map Record.retireObj ++ [.retireObj "Solver"]

def destroyInput (I : InputTree) :=
  [Record.retireObj "h"] ++
  (List.range I.n).reverse.map (fun i => Record.retireObj ("g["++toString i++"] data")) ++
  [.retireObj "g"]

def finishFile : List Record := [.eof,.loopTest 415 false]

abbrev History := List (Record ⊕ (Op ⊕ (Bool × Micro)))

def recordsOf (l : History) := l.filterMap Sum.getLeft?
def detailsOf (l : History) := l.filterMap Sum.getRight?

def anchors (rs : List Record) : History := rs.map Sum.inl
def details (ds : Detailed) : History := ds.map Sum.inr

def attachDP (s : TraceFinal.Caps) : List Record → History
  | [] => []
  | r::rs => .inl r :: (details (expandA s (eraseRec r)) ++
      attachDP (replayCapacity (eraseRec r) s) rs)

theorem history_views (rs : List Record) (ds : Detailed) :
    recordsOf (anchors rs)=rs ∧ detailsOf (anchors rs)=[] ∧
    recordsOf (details ds)=[] ∧ detailsOf (details ds)=ds := by
  have r : recordsOf (anchors rs)=rs ∧ detailsOf (anchors rs)=[] := by
    induction rs <;> simp_all [anchors,recordsOf,detailsOf,Sum.getLeft?,Sum.getRight?]
  refine ⟨r.1,r.2,?_⟩
  induction ds <;> simp_all [details,recordsOf,detailsOf,Sum.getLeft?,Sum.getRight?]
#print axioms history_views

theorem history_cat (x y : History) :
    recordsOf (x++y)=recordsOf x++recordsOf y ∧ detailsOf (x++y)=detailsOf x++detailsOf y :=
  ⟨List.filterMap_append,List.filterMap_append⟩
#print axioms history_cat

theorem attach_exact (s : TraceFinal.Caps) (rs : List Record) :
    recordsOf (attachDP s rs)=rs ∧ detailsOf (attachDP s rs)=expandA s (rs.flatMap eraseRec) := by
  induction rs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    have u := history_views [] (expandA s (eraseRec r))
    have g := ih (replayCapacity (eraseRec r) s)
    rw [attachDP,List.flatMap_cons,expandA_cut]
    constructor
    · change r::recordsOf (_++_)=_
      rw [(history_cat ..).1,u.2.2.1,g.1,List.nil_append]
    · change detailsOf (_++_)=_
      rw [(history_cat ..).2,u.2.2.2,g.2]
#print axioms attach_exact

noncomputable def instanceFlow (b : Board I W) (v : Int) (out : String) : History :=
  let rs := sourceBody b
  let c := replayCapacity (rs.flatMap eraseRec) dpStart
  anchors (setupCase I W) ++ attachDP dpStart rs ++ details (shutdown c) ++
  anchors destroySolver ++ details [.inl (.output v out)] ++ anchors (destroyInput I)

theorem instance_flow (b : Board I W) (v : Int) (out : String) :
    let l := instanceFlow b v out
    recordsOf l=setupCase I W++sourceBody b++destroySolver++destroyInput I ∧
    detailsOf l=decorated ((sourceBody b).flatMap eraseRec) v out ∧
    ∃ before after : History,
      l=before++anchors destroySolver++details [.inl (.output v out)]++after ∧
      after=anchors (destroyInput I) := by
  intro l
  have a (x : List Record) := history_views x []
  have d (x : Detailed) := history_views [] x
  refine ⟨?_,?_,⟨_,_,rfl,rfl⟩⟩
  · simp only [l,instanceFlow,(history_cat ..).1,(a ..).1,(d ..).2.2.1,(attach_exact ..).1,
      List.append_nil]
  · simp only [l,instanceFlow,(history_cat ..).2,(a ..).2.1,(d ..).2.2.2,(attach_exact ..).2,
      List.append_nil,List.nil_append,decorated,dpStart]
#print axioms instance_flow

-- Padding a legal vertex index with the external parent sentinel I.n
-- gives the same short-circuit decision as using the signed -1.
theorem parent_sentinel (b : Board I W) {v : Nat} (h : v∈I.g W.robot) :
    (decide (v≠I.n))=decide ((v:Int)≠ -1) ∧ Index v I.n := by
  have e := (I.edge _ b.start _ h).1
  have n := b.small
  refine ⟨by simp [show v≠I.n by omega,show (v:Int)≠ -1 by omega],?_⟩
  unfold Index
  omega
#print axioms parent_sentinel

def readTokens : Record → Option Nat
  | .input x => some x
  | _ => none

theorem input_tokens (I : InputTree) (W : World) :
    (setupCase I W).filterMap readTokens=I.n::W.robot::I.t::
      (List.range I.n).flatMap (fun i => (W.holes i).toNat::(I.g i).length::I.g i) ∧
    finishFile.filterMap readTokens=[] := by
  have go (l : List Nat) :
      (l.flatMap fun v => [Record.loopTest 421 true,.input v]).filterMap readTokens=l := by
    induction l <;> simp_all [readTokens]
  have rows (l : List Nat) :
      (l.flatMap (inputRow I W)).filterMap readTokens=
        l.flatMap (fun i => (W.holes i).toNat::(I.g i).length::I.g i) := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.filterMap_append,ih,List.flatMap_cons]
      simp only [inputRow,List.filterMap_append,go,List.filterMap_cons,readTokens,List.filterMap_nil,
        List.append_nil,List.cons_append,List.nil_append]
  simp only [setupCase,List.filterMap_append,rows,List.filterMap_cons,readTokens,List.filterMap_nil,
    List.cons_append,List.nil_append]
  simp [fields,finishFile,readTokens]
#print axioms input_tokens

def FileSafe (b : Board I W) (es : Log) (v : Int) (out : String) :=
  let h := instanceFlow b v out
  let core := (solve b zeroed).1
  let a := I.tables (line I W) W.holes
  recordsOf h=setupCase I W++sourceBody b++destroySolver++destroyInput I ∧
  detailsOf h=decorated core v out ∧ (detailsOf h).filterMap visible=es ∧
  (∀ z∈I.g W.robot, (decide (z≠I.n))=decide ((z:Int)≠ -1) ∧ Index z I.n) ∧
  (∀ z∈allReads W.holes (line I W), Index z I.n) ∧
  if f : W.holes W.robot=true then
    if (line I W).all W.holes then
      (sourceBody b).flatMap fromIntervals=[] ∧ tape es=[] ∧ v=↑((line I W).length-1 : Nat)
    else ∃ ne : W.robot≠I.t,
      let j := b.job f ne
      let ds := order j a zeroed
      let n := I.tree.vertices.length
      (sourceBody b).flatMap fromIntervals=ds.flatMap (fun d => woven j a d.2) ∧
      observedSpend j a core v out (sourceBody b)≤4*reduced j a I.n core v out ∧
      observedSpend j a core v out (sourceBody b)≤5765184000*(n*n)*n ∧
      ∀ d∈ds, WeaveOK j a d.2 core ∧
        Scope (6*entryWidth j a*entryWidth j a+4*baseSize j+prefixLive (baseSize j)) []
          ((entriesFlow j a d.2).flatMap entryActs) [] ∧
        ∀ t∈segments j a d, MovePart a n (a.count targets 1) (a.count holes 1) t
  else (sourceBody b).flatMap fromIntervals=[] ∧ tape es=[] ∧ v= -1

theorem file_safe (b : Board I W) {es v out} (run : Executes b zeroed es v out)
    (ea : ExtendedAudit b es v out) (ra : RunAudit b es v out) : FileSafe b es v out := by
  obtain ⟨recEq,detailEq,_⟩ := instance_flow b v out
  obtain ⟨e,eq⟩ := source_body b run ra
  rw [e] at detailEq
  unfold FileSafe
  intro h core a
  refine ⟨recEq,detailEq,by rw [show detailsOf h=_ from detailEq]; exact ra.2.1,
    fun _ m => parent_sentinel b m,fun _ m => (read_bound b _ m).1,?_⟩
  have br := branch_eq b run
  simp only [ExtendedAudit] at ea
  simp only [Branch] at br
  split
  · rename_i f
    rw [dif_pos f] at br eq ea
    split
    · rename_i g
      rw [if_pos g] at br eq ea
      exact ⟨eq,ea.2.2.2,br.2⟩
    · rename_i g
      rw [if_neg g] at eq ea
      obtain ⟨ne,_,_,cover,_,_,_,_,bound⟩ := ea.2.2.2
      rw [dif_pos ne] at eq
      let j := b.job f ne
      have u : Located a I.tree.vertices.length 1 (rows I.tree W.robot W.holes) :=
        I.located b.start (I.path_spec b.start) W.holes
      have bill := measured_total j u I.n core v out (sourceBody b) eq
      refine ⟨ne,eq,bill,Nat.le_trans bill ?_,?_⟩
      · have le := Nat.mul_le_mul_left 4 bound
        simpa only [Nat.mul_assoc,show (5765184000:Nat)=4*1441296000 by decide] using le
      intro d md
      refine ⟨weave_ok j u _ cover,?_,fun _ m => value_parts j u md m⟩
      simpa [baseSize] using (entries_owned j a d.2).2
  · rename_i f
    rw [dif_neg f] at br eq ea
    exact ⟨eq,ea.2.2.2,br.2⟩
#print axioms file_safe

end P2775Temporal.Scan.FinalIntegration
