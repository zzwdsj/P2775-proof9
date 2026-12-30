import TraceFinalRun
import TraceFinalSetup
namespace P2775Temporal.Scan.TraceFinal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

variable {I : InputTree} {T : RootedTree} {W : World}

def driver (j : Job T W) (a : ForwardTables) (init : Option Label) :=
  if 80≤a.n then play j a init 9 {} a.n blank.loc [] else play j a init 1 {} infCost blank.loc []

theorem driver_val (j : Job T W) (a : ForwardTables) (init : Option Label) :
    (driver j a init).2=j.strict a init := by
  unfold driver Job.strict
  split <;> exact play_val ..
#print axioms driver_val

noncomputable def solve (b : Board I W) (init : Option Label) : Run (Option Int) :=
  pre [.read "h[s]" W.robot (W.holes W.robot).toNat] <|
  if f : W.holes W.robot=true then
    let q := path I.g I.t (I.n+I.n) W.robot I.n []
    pre q.1 <|
    match q.2 with
    | .hit l =>
      let ok := allFree W.holes l
      pre (.calc "D" [l.length-1]::ok.1) <|
      if ok.2 then ([],some ((l.length-1 : Nat) : Int))
      else if ne : W.robot≠I.t then
        let a := I.tables l W.holes
        let z := driver (b.job f ne) a init
        (setup I l W.holes++z.1,z.2.map fun r => returnCode r.2)
      else ([],none)
    | _ => ([],none)
  else ([],some (-1))

theorem solve_val (b : Board I W) (init : Option Label) :
    (solve b init).2=b.finalCode init := by
  unfold solve Board.finalCode
  have h := I.path_spec b.start
  unfold pathFrom at h
  simp only [pre,path_val,pathFrom,h,all_val]
  split
  · split
    · rfl
    split
    · simp only [driver_val]
    · rfl
  · rfl
#print axioms solve_val

-- The success relation has no step for a failed physical operation.
def Executes (b : Board I W) (init : Option Label) (es : Log) (v : Int) (out : String) : Prop :=
  (solve b init).2=some v ∧ es=(solve b init).1++[.output v out] ∧ out=printCode v

theorem deterministic {b : Board I W} {init : Option Label} {l r : Log}
    {v w : Int} {s t : String} (x : Executes b init l v s) (y : Executes b init r w t) :
    l=r ∧ v=w ∧ s=t := by
  have e := Option.some.inj (x.1.symm.trans y.1)
  rw [x.2.1,y.2.1,x.2.2,y.2.2,e]
  exact ⟨rfl,rfl,rfl⟩
#print axioms deterministic

theorem refinement (b : Board I W) (init : Option Label) :
    ∃ es v out, Executes b init es v out ∧
      b.finalCode init=some v ∧ v=returnCode b.numeric ∧
      out=(match b.numeric with
        | none => "No solution!\n"
        | some c => toString (c:Int) ++ "\n") ∧
      (∀ B, I.within W B ↔ ∃ c : Nat, v=(c:Int) ∧ c≤B) ∧
      (v= -1 ↔ ∀ B, ¬I.within W B) := by
  let v := returnCode b.numeric
  have h : b.finalCode init=some v := b.final_code init
  refine ⟨(solve b init).1++[.output v (printCode v)],v,printCode v,
    ⟨(solve_val b init).trans h,rfl,rfl⟩,h,rfl,?_,?_,?_⟩
  · have q := b.final_output init
    rw [h] at q
    exact Option.some.inj q
  · intro B
    rw [b.final_spec init B,h]
    simp only [Option.some.injEq]
  · rw [← b.final_impossible init,h,Option.some.injEq]
#print axioms refinement

theorem blocked (b : Board I W) (init : Option Label) (h : W.holes W.robot=false) :
    Executes b init [.read "h[s]" W.robot 0,.output (-1) "No solution!\n"]
      (-1) "No solution!\n" := by
  simp [Executes,solve,pre,h,printCode]
#print axioms blocked

theorem free_path (b : Board I W) (init : Option Label) (f : W.holes W.robot=true)
    {l : List Nat} (h : pathFrom I.g I.n I.t W.robot=.hit l) (ok : l.all W.holes=true) :
    (solve b init).1=
      [.read "h[s]" W.robot 1] ++
        ((path I.g I.t (I.n+I.n) W.robot I.n []).1 ++
          (.calc "D" [l.length-1]::(allFree W.holes l).1)) ∧
    (solve b init).2=some ((l.length-1 : Nat) : Int) := by
  unfold pathFrom at h
  simp only [solve,pre,f,dif_pos,path_val,h,all_val,ok,if_true,List.append_nil]
  exact ⟨rfl,trivial⟩
#print axioms free_path

def attempts (es : Log) : List (Trials × Nat) := es.filterMap fun
  | .tryRound p B => some (p,B)
  | _ => none

def containers (es : Log) : List (String × VecOp) := es.filterMap fun
  | .vector s op => some (s,op)
  | _ => none

def replayCapacity (es : Log) (s : Caps) := es.foldl capacity s

theorem capacity_append (xs ys : Log) (s : Caps) :
    replayCapacity (xs++ys) s=replayCapacity ys (replayCapacity xs s) := by
  exact List.foldl_append
#print axioms capacity_append

end P2775Temporal.Scan.TraceFinal
