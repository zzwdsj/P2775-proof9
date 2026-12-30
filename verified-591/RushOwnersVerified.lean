import RushOwnersFields
namespace P2775Temporal.Scan.FinalIntegration.RushOwners
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

noncomputable section

def Full (b : Board I W) (es : Log) (v : Int) (out : String) :=
  let a := I.tables (line I W) W.holes
  let core := (solve b zeroed).1
  erase (program b v out)=es ∧ InputLife I ∧
  (let r := lineVec (ticks (search I W))
   Life r.cap (arena r) (releaseTape r) ⟨0,0,0,0⟩) ∧
  (W.holes W.robot=false → pathBody I W=[(.plain,[.read "h[s]" W.robot 0])] ∧ rest b=[]) ∧
  ((line I W).all W.holes=true → rest b=[]) ∧
  ∀ f : W.holes W.robot=true, (line I W).all W.holes=false →
    ∃ ne : W.robot≠I.t, let j := b.job f ne
      rest b=setupBody j a ++ passes j a ∧
      FieldProof j a ∧ quota j a=resident j ∧
      (∀ i, i≤a.D →
        let xs := BucketTrace W.holes (sideTrace j a i)
        let c := (binsAt j i (fun v => !W.holes v)).length
        let k := (binsAt j i W.holes).length
        Scope (sideStore j i) (routedHeap [] 0 0) (fillActs xs 0 0) (routedHeap [] c k)) ∧
      (passes j a).flatMap entryTag=(order j a zeroed).map (fun d => (d,rear j a d.2)) ∧
      (∀ d∈order j a zeroed, Joint j a core d.2 ∧
        ∀ p q f x, sections j a (entryWidth j a) d.2=p++.call f x::q →
          (payBlocks j a (entryWidth j a) d.2 f x).flatMap Block.acts=ticketTape j d.2 x) ∧
      ∀ dp, AtStorage j core dp → ∀ s, here j a s →
        quota j a+localCells j a s+dp≤1572*(I.tree.vertices.length*I.tree.vertices.length)

theorem from_execution (b : Board I W) {es : Log} {v : Int} {out : String}
    (run : Executes b zeroed es v out) : Full b es v out := by
  obtain ⟨er,blocked,free⟩ := program_exact b run
  unfold Full
  intro a core
  refine ⟨er,input_life I,(path_exact ..).2,blocked,free,?_⟩
  intro f bad
  have aud := (extended_audit b run).2.2.2
  rw [dif_pos f,if_neg (by simp [bad])] at aud
  obtain ⟨ne,h⟩ := aud
  let j := b.job f ne
  have u : Located a I.tree.vertices.length 1 (rows I.tree W.robot W.holes) :=
    I.located b.start (I.path_spec b.start) W.holes
  have c : CombinedCuts j a core := h.2.2.1
  refine ⟨ne,?_,field_proof j a,quota_eq j u,(setup_exact b f ne).2,(passes_exact j u).2,?_,?_⟩
  · rw [rest,dif_pos f,if_neg (by simp [bad]),dif_pos ne]
  · intro d _
    exact ⟨joint j u c d.2,fun p q flag x e => (cut_pay j u d.2 p q flag x e).2.1⟩
  · intro dp hdp s hs
    obtain ⟨_,_,_,peak,_⟩ := c dp hdp
    rw [quota_eq j u]
    exact (peak s hs).2
#print axioms from_execution

theorem verified (b : Board I W) :
    ∃ es v out, Executes b zeroed es v out ∧ ExtendedAudit b es v out ∧
      Full b es v out ∧ RunAudit b es v out ∧
      (∀ l w s, Executes b zeroed l w s → l=es ∧ w=v ∧ s=out) := by
  obtain ⟨es,v,out,run,ex,ra,uniq,_⟩ := verified_owners b
  exact ⟨es,v,out,run,ex,from_execution b run,ra,uniq⟩
#print axioms verified

end

end P2775Temporal.Scan.FinalIntegration.RushOwners
