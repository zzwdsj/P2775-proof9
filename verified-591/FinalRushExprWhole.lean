import FinalRushExprControl
namespace P2775Temporal.Scan.FinalIntegration.FinalRushExpr
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushRearSafe
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {M H D B : Nat}
local notation "AllIn" => RushRearSafe.Covers

-- Constructors identify actual generators and inputs. No constructor admits an
-- unconstrained Op, test outcome, calc vector or arbitrary sublog.
inductive Site (b : Board I W) : Log → Prop where
  | blocked : W.holes W.robot=false → Index W.robot I.n →
      Site b [.read "h[s]" W.robot 0]
  | first : W.holes W.robot=true → AllIn (TreeOp I W.holes) (firstLog I W) →
      Site b (firstLog I W)
  | setupAt : (line I W).all W.holes=false → RushFrontSafe.LBSetup I W →
      AllIn (SetupOp I W.holes (line I W) (tab I W)) (setup I (line I W) W.holes) →
      Site b (setup I (line I W) W.holes)
  | enter {f : W.holes W.robot=true} {ne : W.robot≠I.t} {d} :
      d∈roundsUsed (b.job f ne) → Limits 0 d.1 d.2 → EntriesOK I (b.job f ne) (tab I W) d →
      Site b (RushFrontSafe.entry (b.job f ne) (tab I W) d)
  | part {f : W.holes W.robot=true} {ne : W.robot≠I.t} {d t} :
      d∈roundsUsed (b.job f ne) → t∈segments (b.job f ne) (tab I W) d →
      Control I W t →
      RushFrontSafe.PartSafe (tab I W) I.tree.vertices.length
        ((tab I W).count targets 1) ((tab I W).count holes 1) t →
      RushFrontSafe.LayerRun (tab I W) I.tree.vertices.length
        ((tab I W).count targets 1) ((tab I W).count holes 1) t →
      Site b (RushFrontSafe.front (b.job f ne) (tab I W) t)
  | leave {f : W.holes W.robot=true} {ne : W.robot≠I.t} {d} :
      d∈roundsUsed (b.job f ne) → Pass (b.job f ne) (tab I W) d →
      EndSafe (b.job f ne) d → Site b (RushFrontSafe.leave (b.job f ne) d)
  | output {v out} : Machine v → out=printCode v → Site b [.output v out]

inductive Whole (b : Board I W) : Log → Prop where
  | empty : Whole b []
  | one {l} : Site b l → Whole b l
  | cat {p q} : Whole b p → Whole b q → Whole b (p++q)

theorem sequence (b : Board I W) {α : Type} {l : List α} {g : α → Log}
    (h : ∀ x∈l, Whole b (g x)) : Whole b (l.flatMap g) := by
  induction l with
  | nil => exact .empty
  | cons x l ih => exact .cat (h _ (.head _)) (ih fun y m => h y (.tail _ m))

def ByPosition (b : Board I W) (es : Log) :=
  ∀ (k : Nat) (o : Op), es[k]?=some o →
    ∃ p l q i, es=p++l++q ∧ k=p.length+i ∧ l[i]?=some o ∧
      Whole b p ∧ Site b l ∧ Whole b q

theorem position {b : Board I W} {es : Log} (run : Whole b es) : ByPosition b es := by
  induction run with
  | empty => intro k o h; simp at h
  | @one l h => exact fun k o m => ⟨[],l,[],k,by simp,by simp,m,.empty,h,.empty⟩
  | @cat x y hx hy ix iy =>
    intro k o m
    by_cases lt : k<x.length
    · rw [List.getElem?_append_left lt] at m
      obtain ⟨p,l,q,i,e,r,v,a,s,z⟩ := ix k o m
      exact ⟨p,l,q++y,i,by rw [e,List.append_assoc (p++l)],r,v,a,s,.cat z hy⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt lt)] at m
      obtain ⟨p,l,q,i,e,r,v,a,s,z⟩ := iy _ o m
      exact ⟨x++p,l,q,i,by rw [e]; simp only [List.append_assoc],
        by rw [List.length_append]; omega,v,.cat hx a,s,z⟩

theorem whole (b : Board I W) {es v out} (run : Executes b zeroed es v out) :
    Whole b es := by
  obtain ⟨entry,_,_,rearRun⟩ := rear b run
  obtain ⟨_,_,_,fst,code,printed,setupOK⟩ := entry
  obtain ⟨fw,layers⟩ := RushFrontSafe.execution_access b run
  have finish : Whole b [.output v out] := .one (.output code printed)
  unfold RushFrontSafe.ForwardAudit at fw
  split at fw
  · rename_i f
    have start : Whole b (firstLog I W) := .one (.first f fst)
    split at fw
    · rw [fw.1]; exact .cat start finish
    rename_i no
    have bad := Bool.eq_false_iff.mpr no
    obtain ⟨ne,lb,front⟩ := fw
    obtain ⟨_,_,passes,_⟩ := rearRun f bad
    let j := b.job f ne
    let a := tab I W
    rw [front.1]
    refine .cat (.cat (.cat start (.one (.setupAt bad lb (setupOK f ne)))) ?_) finish
    apply sequence
    intro d md
    have pass : Pass j a d := passes d md
    obtain ⟨lim,parts⟩ := front.2.2.2.2.1 d md
    refine .cat (.cat (.one (.enter md lim (entries_ok b f ne md pass))) ?_)
      (.one (.leave md pass (end_safe j md)))
    apply sequence
    exact fun t mt => .one (.part md mt (round_controls b f ne md t mt)
      (parts t mt) (layers f ne d md t mt))
  · rename_i no
    rw [fw.1]
    exact .cat (p:=[.read "h[s]" W.robot 0]) (q:=[.output (-1) "No solution!\n"])
      (.one (.blocked (Bool.eq_false_iff.mpr no) ((safety b).1 _ b.start).1))
      (.one (.output (by unfold Machine; decide) rfl))

theorem verified (b : Board I W) :
    ∃ es v out, Executes b zeroed es v out ∧ ExtendedAudit b es v out ∧ RunAudit b es v out ∧
      RushOwners.Full b es v out ∧ Rear b es v out ∧ RushFrontSafe.ForwardAudit b es v out ∧
      FileSafe b es v out ∧ Whole b es ∧ ByPosition b es ∧
      b.finalCode zeroed=some v ∧ v=returnCode b.numeric ∧
      (∀ B, I.within W B ↔ ∃ c : Nat, v=(c:Int) ∧ c≤B) ∧
      (v= -1 ↔ ∀ B, ¬I.within W B) ∧ Safety b := by
  obtain ⟨es,v,out,r,ex,au,own,re,fr,file,rest⟩ := rush_verified_combined b
  have w := whole b r
  exact ⟨es,v,out,r,ex,au,own,re,fr,file,w,position w,rest⟩
#print axioms sequence
#print axioms position
#print axioms whole
#print axioms verified
end P2775Temporal.Scan.FinalIntegration.FinalRushExpr
