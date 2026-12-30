import RushContractsCost
import RushContractsLookup
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
variable {T : RootedTree} {W : World} {a : ForwardTables}

variable {α : Type}

inductive RushTree (α : Type) where
  | leaf
  | node (i : α) (left right : RushTree α)

def rushNodes : RushTree α → List α
  | .leaf => []
  | .node i l r => i :: (rushNodes l ++ rushNodes r)

def rushOrdered (key : α → Triple) : RushTree α → Prop
  | .leaf => True
  | .node i l r => rushOrdered key l ∧ rushOrdered key r ∧
      (∀ k∈rushNodes l, cmp3 (key k) (key i) = .lt) ∧
      (∀ k∈rushNodes r, cmp3 (key k) (key i) = .gt)

-- true means absent. The first test is query < node, the second node < query.
def rushWalk (key : α → Triple) (x : Triple) : RushTree α → Bool × List (Bool × α)
  | .leaf => (true,[])
  | .node i l r =>
    let d := cmp3 x (key i)
    if d=.lt then
      let w := rushWalk key x l
      (w.1,(false,i)::w.2)
    else if d=.gt then
      let w := rushWalk key x r
      (w.1,(false,i)::(true,i)::w.2)
    else (false,[(false,i),(true,i)])

theorem rushTreeBound (key : α → Triple) (x : Triple) (t : RushTree α) :
    (rushWalk key x t).2.length ≤ 2*(rushNodes t).length := by
  induction t with
  | leaf => simp [rushWalk,rushNodes]
  | node i l r il ir =>
    cases h : cmp3 x (key i) <;> simp [rushWalk,rushNodes,h] <;> omega
#print axioms rushTreeBound

theorem rushTreeMiss (key : α → Triple) (x : Triple) (t : RushTree α) (ord : rushOrdered key t) :
    (rushWalk key x t).1=true ↔ ∀ i∈rushNodes t, x≠key i := by
  induction t with
  | leaf => simp [rushWalk,rushNodes]
  | node i l r il ir =>
    obtain ⟨ol,orr,hl,hr⟩ := ord
    have side (k : α) (e : x=key k) : cmp3 x (key i)=cmp3 (key k) (key i) := by rw [e]
    cases h : cmp3 x (key i) with
    | eq =>
      have he := (cmp3_eq ..).mp h
      simp [rushWalk,rushNodes,he,(cmp3_eq (key i) (key i)).mpr rfl]
    | lt =>
      have ne : x≠key i := fun e => by have := (cmp3_eq ..).mpr e; simp [h] at this
      have off : ∀ k∈rushNodes r, x≠key k := by
        intro k m e
        have := (side k e).trans (hr k m)
        simp [h] at this
      simp [rushWalk,rushNodes,h,ne,il ol]
      exact ⟨fun f k m => m.elim (f k) (off k),fun f k m => f k (.inl m)⟩
    | gt =>
      have ne : x≠key i := fun e => by have := (cmp3_eq ..).mpr e; simp [h] at this
      have off : ∀ k∈rushNodes l, x≠key k := by
        intro k m e
        have := (side k e).trans (hl k m)
        simp [h] at this
      simp [rushWalk,rushNodes,h,ne,ir orr]
      exact ⟨fun f k m => m.elim (off k) (f k),fun f k m => f k (.inr m)⟩
#print axioms rushTreeMiss

theorem rushTreeCut (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {p q : List Event} {z : Seed} {b : Bool} (cut : traceKeys j a=p++.emplace z b::q)
    (t : RushTree (Fin (liveNodes p z).length))
    (rep : (rushNodes t).Perm (List.finRange (liveNodes p z).length))
    (ord : rushOrdered (fun i => rushKey j ((liveNodes p z).get i)) t) :
    let key := fun i => rushKey j ((liveNodes p z).get i)
    let w := rushWalk key (rushKey j z) t
    let calls := w.2.map fun d => (d.1,seedVectors j ((liveNodes p z).get d.2))
    w.1=b ∧ w.2.length ≤ 2*(liveNodes p z).length ∧
      2*payload j z + (calls.map (rushDirected (seedVectors j z))).sum ≤ 4*signature T.vertices.length := by
  intro key w calls
  have bound : w.2.length ≤ 2*(liveNodes p z).length := by
    have h := rushTreeBound key (rushKey j z) t
    rw [rep.length_eq,List.length_finRange] at h
    exact h
  refine ⟨?_,bound,rushCutCost j u cut w.2 (by omega)⟩
  have iff : w.1=true ↔ b=true := by
    rw [insertion_result j cut]
    refine (rushTreeMiss key (rushKey j z) t ord).trans ⟨?_,?_⟩
    · intro h y m e
      obtain ⟨i,rfl⟩ := List.get_of_mem m
      exact h i (rep.mem_iff.mpr (in_range _)) e.symm
    · intro h i _ e
      exact h _ (List.get_mem _ i) e.symm
  exact Bool.eq_iff_iff.mpr iff
#print axioms rushTreeCut

end P2775Temporal.Scan.FinalIntegration
