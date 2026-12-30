import FinalRushLifePath
namespace P2775Temporal.Scan.FinalIntegration.FinalRushLife
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushOwners
set_option maxHeartbeats 600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

noncomputable section

def Active (b : Board I W) (es : Log) (v : Int) (out : String)
    (f : W.holes W.robot=true) (ne : W.robot≠I.t) :=
  let j := b.job f ne
  let a := I.tables (line I W) W.holes
  let core := (solve b zeroed).1
  Common j a core (instanceFlow b v out) ∧
  Retained (sideArray j a) ∧
  (sideArray j a).cap=((List.range (a.D+1)).map (sideStore j)).sum ∧
  (sideArray j a).stop=(List.range (a.D+1)).flatMap (fun i => (sidePair j a i).stop) ∧
  (∀ p∈(setupBody j a).flatMap fixed, Retained (array p.1 p.2)) ∧
  ReplayH (2*((a.D+1)*(a.n+1))+(a.n+1)) []
    (((setupBody j a).flatMap tables ++ endSolver.flatMap (releaseLB a)).flatMap atoms) [] ∧
  ∀ d∈order j a zeroed, Branches j a d.2 ∧
    ∃ x y, (recordsOf (instanceFlow b v out)).flatMap fromIntervals=x++woven j a d.2++y

theorem flatMap_cut {α β : Type} (xs : List α) (g : α → List β) {x : α} (hx : x ∈ xs) :
    ∃ l r : List β, xs.flatMap g = l ++ g x ++ r := by
  obtain ⟨a,b,e⟩ := List.mem_iff_append.mp hx
  exact ⟨a.flatMap g,b.flatMap g,by rw [e,List.flatMap_append,List.flatMap_cons]; simp only [List.append_assoc]⟩
theorem active_run (b : Board I W) {es v out} (exec : Executes b zeroed es v out)
    (full : Full b es v out) (file : FileSafe b es v out) (ea : ExtendedAudit b es v out)
    (f : W.holes W.robot=true) (bad : (line I W).all W.holes=false) :
    ∃ ne : W.robot≠I.t, Active b es v out f ne := by
  obtain ⟨ne,c⟩ := from_audits b full file (whole_capacity b exec) exec f bad
  let a := I.tables (line I W) W.holes
  let j := b.job f ne
  obtain ⟨_,_,field,_,side,_⟩ := full.2.2.2.2.2 f bad
  obtain ⟨s,cap,close⟩ := side_array j (a:=a) side
  have g := ea.2.2.2
  have w := file.2.2.2.2.2
  rw [dif_pos f,if_neg (by simp [bad])] at g w
  obtain ⟨_,_,seen,_⟩ := g
  obtain ⟨_,intervals,_⟩ := w
  refine ⟨ne,?_⟩
  unfold Active
  dsimp only
  refine ⟨c,?_,?_,?_,?_,?_,?_⟩
  · exact retained s
  · exact cap
  · exact close
  · intro p hp
    exact retained (array_ok p.1 p.2)
  · exact (solver_fields j (a:=a) side field).2.2
  
  · intro d md
    refine ⟨branches j (a:=a) seen d.2,?_⟩
    have nil := envelope I W fromIntervals (fun _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ => rfl)
    rw [file.1]
    simp only [List.flatMap_append,nil.1,nil.2.1,nil.2.2,List.nil_append,List.append_nil]
    rw [intervals]
    change ∃ x y, (order j a zeroed).flatMap (fun z => woven j a z.2)=x++woven j a d.2++y
    exact flatMap_cut (order j a zeroed) (fun z => woven j a z.2) md
#print axioms active_run

def Result (b : Board I W) (es : Log) (v : Int) (out : String) :=
  let h := instanceFlow b v out
  (timeline I.n h).filterMap srcOf=h ∧
  (detailsOf h).filterMap visible=es ∧
  Retained (adjacencyRows I) ∧
  ReplayH (2*I.n) [] (([Act.make .graph I.n,.make .h I.n,
    .drop .h (bulk I.n),.drop .graph (bulk I.n)]).flatMap atoms) [] ∧
  LineLife I W ∧
  if f : W.holes W.robot=true then
    if (line I W).all W.holes then rest b=[] ∧ tape es=[]
    else ∃ ne : W.robot≠I.t, Active b es v out f ne
  else rest b=[] ∧ tape es=[]

theorem result (b : Board I W) {es v out} (run : Executes b zeroed es v out)
    (full : Full b es v out) (file : FileSafe b es v out) (ea : ExtendedAudit b es v out) :
    Result b es v out := by
  refine ⟨(projections ..).1,file.2.2.1,(graph_rows I).1,micro_scope full.2.1.1,
    path_life b full,?_⟩
  have h := ea.2.2.2
  split
  · rename_i f
    rw [dif_pos f] at h
    split
    · rename_i t
      rw [if_pos t] at h
      exact ⟨full.2.2.2.2.1 t,h⟩
    · rename_i t
      exact active_run b run full file ea f (Bool.eq_false_iff.mpr t)
  · rename_i f
    rw [dif_neg f] at h
    exact ⟨(full.2.2.2.1 (Bool.eq_false_iff.mpr f)).2,h⟩
#print axioms result

theorem verified (b : Board I W) :
    ∃ es v out, Executes b zeroed es v out ∧ Full b es v out ∧
      FileSafe b es v out ∧ Result b es v out ∧ b.finalCode zeroed=some v ∧
      v=returnCode b.numeric ∧ Safety b := by
  obtain ⟨es,v,out,run,ea,_,full,_,_,file,final,ret,_,_,safe⟩ := rush_verified_combined b
  exact ⟨es,v,out,run,full,file,result b run full file ea,final,ret,safe⟩
#print axioms verified
end

end P2775Temporal.Scan.FinalIntegration.FinalRushLife

