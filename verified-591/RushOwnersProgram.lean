import RushOwnersSchedule
namespace P2775Temporal.Scan.FinalIntegration.RushOwners
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

noncomputable section

def fields : List Name := [.line,.loc,.tasks,.holes,.taskLB,.holeLB,.side]
def create (x : Name) : Statement := (.construct x,[])
def destroy (x : Name) : Statement := (.destroy x,[])

def input (I : InputTree) : List Statement :=
  [create .graph,(.install .graph I.n,[]),create .h,(.install .h I.n,[])] ++
    (List.range I.n).map (fun u => (Tag.graphRow u (I.g u).length,[]))

def beginSolver : List Statement := fields.map create ++ [(.dpStart,[])]
def endSolver : List Statement := (.dpExit,[])::fields.reverse.map destroy

def shell (I : InputTree) (body : List Statement) (v : Int) (out : String) :=
  input I ++ beginSolver ++ body ++ endSolver ++
    [(.plain,[.output v out]),destroy .h,destroy .graph]

theorem shell_order (I : InputTree) (body : List Statement) (v : Int) (out : String) :
    erase (shell I body v out)=erase body++[.output v out] ∧
    endSolver=[(.dpExit,[]),destroy .side,destroy .holeLB,destroy .taskLB,
      destroy .holes,destroy .tasks,destroy .loc,destroy .line] ∧
    (input I).length=4+I.n := by
  have h (l : List Nat) : erase (l.map fun u => (Tag.graphRow u (I.g u).length,[]))=[] := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  have bi : erase (input I)=[] := by rw [input,erase_append,h]; rfl
  have op : erase beginSolver=[] := rfl
  have cl : erase endSolver=[] := rfl
  refine ⟨?_,rfl,by simp [input]; omega⟩
  rw [shell,erase_append,erase_append,erase_append,erase_append,bi,op,cl]
  simp only [List.nil_append,List.append_nil]
  rfl
#print axioms shell_order

def pathBody (I : InputTree) (W : World) : List Statement :=
  (.plain,[.read "h[s]" W.robot (W.holes W.robot).toNat]) ::
  ((search I W).map (fun x => (Tag.pathStep x.1,x.2)) ++
    if W.holes W.robot then
      [(.plain,.calc "D" [(line I W).length-1]::(allFree W.holes (line I W)).1)]
    else [])

theorem path_exact (I : InputTree) (W : World) :
    erase (pathBody I W)=firstLog I W ∧
    let v := lineVec (ticks (search I W))
    Life v.cap (arena v) (releaseTape v) ⟨0,0,0,0⟩ := by
  constructor
  · unfold pathBody erase firstLog ops
    rw [List.flatMap_cons,List.flatMap_append,List.flatMap_map]
    split <;> simp [Function.comp_def]
  · exact drop_steps _ (line_fold _ ⟨0,0,0⟩ (Nat.le_refl _)).1
#print axioms path_exact

def rest (b : Board I W) : List Statement :=
  if f : W.holes W.robot=true then
    if (line I W).all W.holes then [] else
    if ne : W.robot≠I.t then
      let j := b.job f ne
      let a := I.tables (line I W) W.holes
      setupBody j a ++ passes j a
    else []
  else []

def program (b : Board I W) (v : Int) (out : String) :=
  shell I (pathBody I W ++ rest b) v out

theorem program_exact (b : Board I W) {es : Log} {v : Int} {out : String}
    (run : Executes b zeroed es v out) :
    erase (program b v out)=es ∧
    (W.holes W.robot=false → pathBody I W=[(.plain,[.read "h[s]" W.robot 0])] ∧ rest b=[]) ∧
    ((line I W).all W.holes=true → rest b=[]) := by
  refine ⟨?_,fun h => by simp [pathBody,rest,search,h],fun h => by simp [rest,h]⟩
  rw [program,(shell_order ..).1,erase_append,(path_exact ..).1,run.2.1]
  apply congrArg (· ++ _)
  by_cases f : W.holes W.robot=true
  · cases e : (line I W).all W.holes with
    | true =>
      have g := (free_path b zeroed f (I.path_spec b.start) e).1
      rw [g]
      simp only [rest,dif_pos f,if_pos e,erase,List.flatMap_nil,List.append_nil,
        firstLog,search,if_pos f,(dfs_eq ..).1]
      rw [f]; rfl
    | false =>
      obtain ⟨ne,eq,_⟩ := enter_job b zeroed f e
      have u := I.located b.start (I.path_spec b.start) W.holes
      rw [eq,rest,dif_pos f,if_neg (by simp [e]),dif_pos ne]
      simp only [erase_append,(setup_exact b f ne).1,(passes_exact (a:=I.tables (line I W) W.holes) (b.job f ne) u).1,
        pre,List.append_assoc]
  · simp [solve,pre,firstLog,rest,search,f,ops,erase]
#print axioms program_exact

def InputLife (I : InputTree) :=
  let n := I.n
  Scope (2*n) [] [.make .graph n,.make .h n,.drop .h (bulk n),.drop .graph (bulk n)] [] ∧
  (∀ u∈List.range n, let k := (I.g u).length
    Scope k [] [.make .graph k,.drop .graph (bulk k)] []) ∧
  ∀ p q, List.range n=p++q →
    (p.map fun u => (I.g u).length).sum+2*n≤inputSlots I.adjacency+2*n

theorem bulk_scope (x : Name) (k : Nat) :
    Scope k [] [.make x k,.drop x (bulk k)] [] :=
  .step (.make _ _ (Nat.le_of_eq (Nat.zero_add k)))
    (.step (.drop _ _ (Nat.le_refl _) (local_life k 0).2.1) (.nil (Nat.zero_le _)))
#print axioms bulk_scope

theorem input_life (I : InputTree) : InputLife I := by
  unfold InputLife
  intro n
  refine ⟨?_,fun _ _ => bulk_scope ..,?_⟩
  · have d := (local_life n 0).2.1
    refine .step (.make _ _ ?_) (.step (.make _ _ ?_)
      (.step (.drop _ _ ?_ d) (.step (.drop _ _ ?_ d) (.nil (Nat.zero_le _)))))
    all_goals simp [used,bulk]; omega
  · intro p q eq
    change _≤((List.range n).map fun u => (I.g u).length).sum+2*n
    rw [eq,List.map_append,sum_append]
    omega
#print axioms input_life

end

end P2775Temporal.Scan.FinalIntegration.RushOwners
