import FinalRushLifeDP
namespace P2775Temporal.Scan.FinalIntegration.FinalRushLife
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushOwners
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def zeroA : Arena := ⟨0,0,0,0⟩
def startD := atD dpStart emptyData

theorem exit_dp (j : Job T W) {l : Log} (script : Script 0 (tape l) (batches j) (trims j))
    (v : Int) (out : String) :
    ∃ z, Run DStep (validD (cover j l)) startD (decorated l v out) z ∧
      z.r=zeroA ∧ z.c=zeroA ∧ z.data.rs=([],[]) ∧ z.data.cs=([],[]) := by
  obtain ⟨d,run,h⟩ := core_data j script [] l rfl emptyData ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  let s := replayCapacity l dpStart
  obtain ⟨_,c,r,_⟩ := dp_events v out script
  change s.cur.size=0 at c
  change s.rows.size=0 at r
  have sh : shutdown s=[.inr (false,.release),.inr (true,.release)] := by
    simp [shutdown,hidden,micro,retire,c,r]
  have f : microStep (arena s.cur) .release=some zeroA := by simp [microStep,arena,c,zeroA]
  have g : microStep (arena s.rows) .release=some zeroA := by simp [microStep,arena,r,zeroA]
  let y := alter d false .release
  let z := alter y true .release
  have a : validD (cover j l) (atD s d) :=
    ⟨h,boundary j (p:=l) (q:=[]) (List.append_nil _).symm d⟩
  have b : validD (cover j l) ⟨arena s.rows,zeroA,y⟩ := by
    obtain ⟨w,m,e⟩ := a.2
    refine ⟨⟨h.1,⟨rfl,rfl⟩⟩,w,m,?_⟩
    simp only [total,atD,arena,zeroA] at e ⊢
    omega
  have endOk : validD (cover j l) ⟨zeroA,zeroA,z⟩ := by
    obtain ⟨w,m,_⟩ := a.2
    exact ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,w,m,Nat.zero_le _⟩
  refine ⟨⟨zeroA,zeroA,z⟩,?_,rfl,rfl,rfl,rfl⟩
  change Run _ _ _ (expandA dpStart l ++ shutdown s ++ [.inl (.output v out)]) _
  rw [List.append_assoc,sh]
  exact run.cat (.cons a (.cur _ _ _ _ _ f) (.cons b (.row _ _ _ _ _ g)
    (.cons endOk (.note _ _ _ _) (.nil endOk))))
#print axioms exit_dp

-- Splitting one actual history splits every projection at that very occurrence.
variable {E : Type}
abbrev Stamp := Record ⊕ Detail
def liftOne (f : Record → List E) : Stamp → List E
  | .inl r => f r
  | .inr _ => []

theorem on_history (f : Record → List E) (l : History) :
    l.flatMap (liftOne f)=(recordsOf l).flatMap f := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp only [List.flatMap_cons,liftOne,ih,recordsOf,List.filterMap_cons,
      Sum.getLeft?,List.nil_append]
#print axioms on_history

def dpCut (j : Job T W) (core : Log) (x y : History) (z : DHeap) :=
  Run DStep (validD (cover j core)) startD (detailsOf x) z ∧
  sync z ∧ cover j core (total z) ∧
  ∃ t, Run DStep (validD (cover j core)) z (detailsOf y) t ∧
    t.r=zeroA ∧ t.c=zeroA ∧ t.data.rs=([],[]) ∧ t.data.cs=([],[])

theorem history_dp (j : Job T W) {core : Log} {v out} {l : History}
    (script : Script 0 (tape core) (batches j) (trims j))
    (eq : detailsOf l=decorated core v out) (x y : History) (cut : l=x++y) :
    ∃ z, dpCut j core x y z := by
  obtain ⟨t,run,g⟩ := exit_dp j script v out
  rw [← eq,cut,(history_cat ..).2] at run
  obtain ⟨m,p,h,q⟩ := run.split _ _ rfl
  exact ⟨m,p,h.1,h.2,t,q,g⟩
#print axioms history_dp

end P2775Temporal.Scan.FinalIntegration.FinalRushLife
