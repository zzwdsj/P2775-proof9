import FinalIntegrationDPStorage
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

theorem visit_tape (p : Nat) (f : Nat → TraceFinal.Run Search)
    (h : ∀ v, strip event (f v).1=[]) (l : List Nat) :
    strip event (visitNext p f l).1=[] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [visitNext]
    by_cases e : x=p
    · simp only [e,if_true,pre,strip_app,ih]; rfl
    cases b : (f x).2 <;> simp only [pre,if_neg e,b,strip_app,h,ih] <;> rfl
#print axioms visit_tape

theorem path_tape (g : Nat → List Nat) (t k u p : Nat) (l : List Nat) :
    strip event (TraceFinal.path g t k u p l).1=[] := by
  induction k generalizing u p l with
  | zero => rfl
  | succ k ih =>
    rw [TraceFinal.path]
    split
    · rfl
    dsimp only
    rw [strip_app,strip_app,visit_tape _ _ (fun v => ih v u (l++[u]))]
    split <;> rfl
#print axioms path_tape

theorem firstlog_tape (I : InputTree) (W : World) : strip event (firstLog I W)=[] := by
  have h (l : List Nat) : strip event (allFree W.holes l).1=[] := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [allFree]
      split
      · rw [pre,strip_app,ih]; rfl
      · rfl
  unfold firstLog search
  split
  · simp only [(dfs_eq ..).1,strip_app,path_tape,strip_cons,h,event,strip_nil,List.nil_append]
  · rfl
#print axioms firstlog_tape

theorem setup_tape (I : InputTree) (l : List Nat) (A : Holes) :
    strip event (setup I l A)=[] := by
  have h (i : Nat) : strip event (sideOps I l A i)=[] := by
    simp only [sideOps,strip_app,strip_many,strip_ite,collect_tape]
    sweep_tape
  simp only [setup,strip_many,strip_app,strip_ite,h,tableOps]
  sweep_tape
#print axioms setup_tape

def DPBound (j : Job T W) (x y : Log) :=
  let s := replayCapacity x (fresh (0,0) 0)
  AtCut j x y ∧ ∃ w, Storage j w ∧ liveDP s≤w ∧
    match tape y with
    | [] => True
    | e::_ => validChange s e ∧ migrating s e≤w

theorem cut_bound {j : Job T W} {x y : Log}
    (h : Script 0 (tape (x++y)) (batches j) (trims j)) : DPBound j x y := by
  have k := all_cuts h
  refine ⟨k,?_⟩
  unfold AtCut at k
  dsimp only at k ⊢
  cases e : tape y with
  | nil =>
    rw [e] at k
    refine ⟨_,.boundary (batches j) [] (List.append_nil _).symm,?_,trivial⟩
    rw [k,liveDP,Carry.atSize,prior_travel]
    exact Nat.le_refl _
  | cons z zs =>
    rw [e] at k
    obtain ⟨v,w,g,d⟩ := point_storage k
    refine ⟨w,g,Nat.le_trans ?_ d,v,d⟩
    cases z <;> exact Nat.le_add_right _ _
#print axioms cut_bound

def FullDP (b : Board I W) (es : Log) :=
  if f : W.holes W.robot=true then
    if (line I W).all W.holes then tape es=[] else
    ∃ ne : W.robot≠I.t,
      let j := b.job f ne
      let s := replayCapacity es (fresh (0,0) 0)
      Script 0 (tape es) (batches j) (trims j) ∧
      s=(prior (batches j)).atSize 0 ∧ capsOf s=(Phys.travel (0,0) (batches j)).1 ∧
      ∀ x y, es=x++y → DPBound j x y
  else tape es=[]

theorem whole_capacity (b : Board I W) {es : Log} {v : Int} {out : String}
    (run : Executes b zeroed es v out) : FullDP b es := by
  have h := branch_eq b run
  unfold FullDP
  unfold Branch at h
  dsimp only at h
  split
  · rename_i f
    rw [dif_pos f] at h
    split
    · rename_i g
      rw [if_pos g] at h
      rw [h.1,tape,strip_app,firstlog_tape]; rfl
    · rename_i g
      obtain ⟨ne,e,_⟩ := enter_job b zeroed f (Bool.eq_false_iff.mpr g)
      let j := b.job f ne
      have t := driver_script j (I.located b.start (I.path_spec b.start) W.holes)
      have s : Script 0 (tape es) (batches j) (trims j) := by
        rw [run.2.1,e,pre]
        simp only [tape,strip_app,firstlog_tape,setup_tape,strip_cons,strip_nil,event,
          List.nil_append,List.append_nil]
        exact t
      have r : replayCapacity es (fresh (0,0) 0)=(prior (batches j)).atSize 0 := by
        rw [replay_tape]; exact s.run initialCarry
      refine ⟨ne,s,r,?_,fun x y he => cut_bound (he ▸ s)⟩
      rw [r]; exact prior_travel _
  · rename_i f
    rw [dif_neg f] at h
    rw [h.1]; rfl
#print axioms whole_capacity
end P2775Temporal.Scan.FinalIntegration
