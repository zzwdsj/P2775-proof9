import FinalRushLifeLanes
namespace P2775Temporal.Scan.FinalIntegration.FinalRushLife
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushOwners
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

variable {E : Type}
def PassData (j : Job T W) (a : ForwardTables) (core : Log) :=
  ∀ d∈order j a zeroed, Joint j a core d.2 ∧ WeaveOK j a d.2 core ∧
    Scope (entryLimit (entryWidth j a) (baseSize j)) []
      ((entriesFlow j a d.2).flatMap entryActs) []

theorem rounds (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {core K} (h : PassData j a core) (allow : Allows j a K) :
    Lanes j a K (driverFlow j a) := by
  apply lanes_many
  intro d md
  obtain ⟨b,w,e⟩ := h d md
  have ent := entries_lanes j u allow b w e
  rw [order,(driver_cut j u zeroed).2] at md
  have fr := lanes_many (j:=j) (a:=a) (K:=K) (segments j a d)
    (frontFlow a T.vertices.length (a.count targets 1) (a.count holes 1))
    (front_lanes j allow md)
  have plain (l : Log) : Lanes j a K [.code l] := lanes_empty _ _ _ rfl rfl rfl
  unfold roundFlow
  dsimp only
  refine lanes_cat (lanes_cat (lanes_cat (lanes_cat (plain _) ent) fr) (plain _)) ?_
  split
  · exact lanes_empty _ _ _ rfl rfl rfl
  · exact plain _
#print axioms rounds

theorem envelope (I : InputTree) (W : World) (f : Record → List E)
    (input : ∀ x, f (.input x)=[]) (test : ∀ i b, f (.loopTest i b)=[])
    (mk : ∀ x n, f (.birth x n)=[]) (dr : ∀ x, f (.retireObj x)=[]) :
    (setupCase I W).flatMap f=[] ∧ destroySolver.flatMap f=[] ∧
      (destroyInput I).flatMap f=[] := by
  have inner (l : List Nat) :
      (l.flatMap fun v => [Record.loopTest 421 true,.input v]).flatMap f=[] := by
    induction l <;> simp_all only [List.flatMap_nil,List.flatMap_cons,List.flatMap_append,
      input,test,List.nil_append]
  have rows (l : List Nat) : (l.flatMap (inputRow I W)).flatMap f=[] := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.flatMap_append,ih]
      simp only [inputRow,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,input,test,
        mk,inner,List.nil_append]
  have gone (l : List Nat) :
      (l.map (fun i => Record.retireObj ("g["++toString i++"] data"))).flatMap f=[] := by
    induction l <;> simp_all only [List.map_nil,List.map_cons,List.flatMap_nil,List.flatMap_cons,
      dr,List.nil_append]
  simp only [setupCase,destroySolver,destroyInput,FinalIntegration.fields,List.reverse_cons,
    List.reverse_nil,List.map_append,List.map_cons,List.map_nil,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,rows,gone,input,test,mk,dr,List.nil_append,and_self]
#print axioms envelope

theorem around (I : InputTree) (W : World) (j : Job T W) {K} (body : List Record)
    (r : Lanes j a K body) :
    Lanes j a K (setupCase I W++body++destroySolver++destroyInput I) := by
  have e := envelope I W entryActs (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
  have g := envelope I W (localR T.vertices.length) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl)
  have f := envelope I W nodeR (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
  exact lanes_cat (lanes_cat (lanes_cat (lanes_empty _ _ _ e.1 g.1 f.1) r)
    (lanes_empty _ _ _ e.2.1 g.2.1 f.2.1)) (lanes_empty _ _ _ e.2.2 g.2.2 f.2.2)
#print axioms around

inductive Beat where
  | src (s : Stamp)
  | entry (e : Atom)
  | localOp (e : Atom)
  | node (e : NodeOp)

def srcOf : Beat → Option Stamp
  | .src x => some x
  | _ => none
def entryOf : Beat → Option Atom
  | .entry e => some e
  | _ => none
def localOf : Beat → Option Atom
  | .localOp e => some e
  | _ => none
def nodeOf : Beat → Option NodeOp
  | .node e => some e
  | _ => none

def expandStamp (n : Nat) (s : Stamp) :=
  Beat.src s :: (((liftOne entryActs s).flatMap atoms).map Beat.entry ++
    ((liftOne (localR n) s).flatMap atoms).map Beat.localOp ++
    (liftOne nodeR s).map Beat.node)

def timeline (n : Nat) (l : History) := l.flatMap (expandStamp n)

theorem projections (n : Nat) (l : History) :
    let xs := timeline n l
    xs.filterMap srcOf=l ∧
    xs.filterMap entryOf=((recordsOf l).flatMap entryActs).flatMap atoms ∧
    xs.filterMap localOf=((recordsOf l).flatMap (localR n)).flatMap atoms ∧
    xs.filterMap nodeOf=(recordsOf l).flatMap nodeR := by
  dsimp only [timeline]
  rw [← on_history,← on_history,← on_history]
  induction l with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons s l ih =>
    have nil {α β : Type} (xs : List α) : xs.filterMap (fun _ => (none : Option β))=[] := by
      induction xs <;> simp_all
    have someEq {α : Type} (xs : List α) : xs.filterMap (fun x => some x)=xs := by
      induction xs <;> simp_all
    simp only [List.flatMap_cons,List.flatMap_append,List.filterMap_append,expandStamp,
      List.filterMap_cons,List.filterMap_map,Function.comp_def,srcOf,entryOf,localOf,nodeOf,
      nil,someEq,List.nil_append,List.append_nil,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2,and_self,List.singleton_append]
#print axioms projections

end P2775Temporal.Scan.FinalIntegration.FinalRushLife
