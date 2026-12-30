import FinalRushBillPublic
namespace P2775Temporal.Scan.FinalIntegration.FinalRushBill
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def witnessSteps (key : α → Triple) (x : Triple) (l : List α) : List (Bool × α) :=
  l.flatMap fun i => if cmp3 x (key i) = .lt then [(false,i)] else [(false,i),(true,i)]

theorem witness_len (key : α → Triple) (x : Triple) (l : List α) :
    (witnessSteps key x l).length ≤ 2*l.length := by
  induction l with
  | nil => simp [witnessSteps]
  | cons i is ih =>
    simp only [witnessSteps,List.flatMap_cons,List.length_append,List.length_cons] at *
    split <;> simp_all <;> omega

def witnessStream (j : Job T W) : Stream := fun p z =>
  witnessSteps (fun i => triple (seedVectors j ((liveNodes p z).get i)))
    (triple (seedVectors j z)) (indices j p z).1

def witnessSet (j : Job T W) : SetLog j := accept j (witnessStream j) (fun _ => true)

noncomputable def witnessLibrary (b : Board I W) : Library b :=
  fun f ne _ => witnessSet (b.job f ne)

theorem witness_hit (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {p q : List Event} {z : Seed} {b : Bool} (cut : traceKeys j a=p++.emplace z b::q) :
    (witnessSet j).calls p z=witnessStream j p z ∧ SearchResult j a p z b := by
  let l := liveNodes p z
  let key := fun i => triple (seedVectors j (l.get i))
  let x := triple (seedVectors j z)
  obtain ⟨s,_,_⟩ := descent key x l.length (List.finRange l.length) (by simp)
  have h : (indices j p z).1.length ≤ l.length := by simpa [indices,l,key,x] using s.length_le
  refine ⟨uncut j _ _ cut ?_,seen_search_result j u cut⟩
  have lim := witness_len key x (indices j p z).1
  change (witnessSteps key x (indices j p z).1).length ≤ 2*(l.length+1)
  omega

def witnessReads (x : Vectors) (ds : List (Bool × Vectors)) :=
  ds.map fun d => (binaryResult x d,rushDirected x d)

theorem witness_reads (x : Vectors) (ds : List (Bool × Vectors)) :
    Reads x ds (witnessReads x ds) := by
  induction ds with
  | nil => exact .nil
  | cons d ds ih => exact .next rfl (Nat.le_refl _) ih

def witnessEmplace (j : Job T W) {p q : List Event} {z : Seed} {b : Bool}
    (cut : traceKeys j a=p++.emplace z b::q) : Emplace j z where
  before := liveNodes p z
  after := liveNodes p z++if b then [z] else []
  second := b
  unique := by rw [insertion_result j cut]; rfl
  change := .refl _

theorem witness_public (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {p q : List Event} {z : Seed} {b : Bool} (cut : traceKeys j a=p++.emplace z b::q) :
    let r := witnessSet j
    let e := witnessEmplace j cut
    let ds := directions j a r z
    let log := witnessReads (seedVectors j z) ds
    e.second=b ∧ inserted j a z=e.second ∧
    e.after.Perm (liveNodes p z++if b then [z] else []) ∧
    log.length≤2*(e.before.length+1) ∧
    (e.after.map (payload j)).sum+(if !b && r.eager z then payload j z else 0)=
      (e.before.map (payload j)).sum+rushCopies b (r.eager z)*payload j z ∧
    2*payload j z+(log.map Prod.snd).sum≤4*signature T.vertices.length := by
  exact public_cut j u _ cut (witnessEmplace j cut) (.refl _) _ (witness_reads _ _)

theorem concrete_case_bound (b : Board I W) {es v out} (run : Executes b zeroed es v out)
    (ra : RunAudit b es v out) (fs : FileSafe b es v out) :
    caseSpend b v out (witnessLibrary b)<28825920241*cube I.n :=
  (cubic b run ra fs (witnessLibrary b)).2

#print axioms witness_reads
#print axioms witnessEmplace
#print axioms witness_public
#print axioms concrete_case_bound
#print axioms witness_len
#print axioms witness_hit
#print axioms witnessLibrary
end P2775Temporal.Scan.FinalIntegration.FinalRushBill

