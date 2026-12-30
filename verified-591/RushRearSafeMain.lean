import RushRearSafeSetup
namespace P2775Temporal.Scan.FinalIntegration.RushRearSafe
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

structure Case where
  tree : InputTree
  world : World
  board : Board tree world

def rowTokens (I : InputTree) (W : World) (i : Nat) :=
  (W.holes i).toNat :: (I.g i).length :: I.g i

def tokens (c : Case) :=
  c.tree.n :: c.world.robot :: c.tree.t ::
    (List.range c.tree.n).flatMap (rowTokens c.tree c.world)

def InputSafe (I : InputTree) (W : World) :=
  0<I.n ∧ I.n<1000 ∧ Machine I.n ∧ Index W.robot I.n ∧ Index I.t I.n ∧
  ∀ i∈List.range I.n, Index i I.n ∧ Machine ((i:Int)+1) ∧
    Index (W.holes i).toNat 2 ∧ Machine (I.g i).length ∧
    (∀ j<(I.g i).length, Index j (I.g i).length ∧
      ∃ v, (I.g i)[j]?=some v ∧ Index v I.n) ∧
    Covers (fun x : Nat => Machine x) (rowTokens I W i)

theorem input_safe (b : Board I W) : InputSafe I W := by
  have s := b.start
  have t := I.target
  have hi := b.small
  refine ⟨by omega,hi,by unfold Machine; omega,((safety b).1 _ s).1,
    ((safety b).1 _ t).1,?_⟩
  intro i m
  have lt := List.mem_range.mp m
  obtain ⟨ix,bit,len,vs,_⟩ := (safety b).1 _ lt
  refine ⟨ix,by unfold Machine; omega,bit,by unfold Machine; omega,?_,?_⟩
  · intro j hj
    exact ⟨by unfold Index; omega,_,List.getElem?_eq_getElem hj,vs _ (List.getElem_mem hj)⟩
  · refine cons.mpr ⟨?_,cons.mpr ⟨by unfold Machine; omega,?_⟩⟩
    · unfold Index at bit
      unfold Machine; omega
    · intro v mv
      have := (I.edge _ lt _ mv).1
      unfold Machine; omega

def extract : List Nat → Option (Nat × List Nat)
  | [] => none
  | x::xs => some (x,xs)

def header (xs : List Nat) := do
  let (n,r) ← extract xs
  let (s,r) ← extract r
  let (t,r) ← extract r
  pure (n,s,t,r)

def readRows : Nat → List Nat → Option (List (Nat × List Nat) × List Nat)
  | 0,xs => some ([],xs)
  | n+1,xs => do
    let (h,xs) ← extract xs
    let (m,xs) ← extract xs
    if m≤xs.length then
      let (rows,r) ← readRows n (xs.drop m)
      pure ((h,xs.take m)::rows,r)
    else none

theorem read_rows (I : InputTree) (W : World) (is tail : List Nat) :
    readRows is.length (is.flatMap (rowTokens I W)++tail)=
      some (is.map (fun i => ((W.holes i).toNat,I.g i)),tail) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.length_cons,List.flatMap_cons,rowTokens,List.cons_append,List.append_assoc,
      readRows,extract,Option.bind_eq_bind,Option.some_bind,List.length_append,
      Nat.le_add_right,if_true,List.drop_left,List.take_left,ih,List.map_cons]
    rfl

def Entry (b : Board I W) (es : Log) (v : Int) (out : String) :=
  Executes b zeroed es v out ∧ ExtendedAudit b es v out ∧ Branch b es v out ∧
  Covers (TreeOp I W.holes) (firstLog I W) ∧ Machine v ∧ out=printCode v ∧
  (∀ (f : W.holes W.robot=true) (ne : W.robot≠I.t),
    Covers (SetupOp I W.holes (line I W) (tab I W)) (setup I (line I W) W.holes))

theorem entry (b : Board I W) {es v out} (run : Executes b zeroed es v out) :
    Entry b es v out := by
  have eq := (solve_val b zeroed).trans (b.final_code zeroed)
  have ev := Option.some.inj (run.1.symm.trans eq)
  exact ⟨run,extended_audit b run,branch_eq b run,first_ops b,ev.symm ▸ (safety b).2.2.2.2.2.2.2.2.2.1,
    run.2.2,setup_ops b⟩

inductive Main : List Nat → List (Log × Int × String) → Prop where
  | eof {xs} : header xs=none → Main xs []
  | step {xs body tail es v out runs} (c : Case) :
      header xs=some (c.tree.n,c.world.robot,c.tree.t,body) →
      readRows c.tree.n body=some ((List.range c.tree.n).map
        (fun i => ((c.world.holes i).toNat,c.tree.g i)),tail) →
      InputSafe c.tree c.world → Entry c.board es v out → Main tail runs →
      Main xs ((es,v,out)::runs)

theorem main_eof (cs : List Case) :
    ∃ runs, Main (cs.flatMap tokens) runs ∧ runs.length=cs.length := by
  induction cs with
  | nil => exact ⟨[],.eof rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨runs,rest,len⟩ := ih
    obtain ⟨es,v,out,run,_⟩ := verified_owners c.board
    have rows := read_rows c.tree c.world (List.range c.tree.n) (cs.flatMap tokens)
    rw [List.length_range] at rows
    exact ⟨_,.step c rfl rows (input_safe c.board) (entry c.board run) rest,by simp [len]⟩

#print axioms input_safe
#print axioms read_rows
#print axioms entry
#print axioms main_eof
end P2775Temporal.Scan.FinalIntegration.RushRearSafe

