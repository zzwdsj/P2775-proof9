import FinalRushBillFile
namespace P2775Temporal.Scan.FinalIntegration.FinalRushBill
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Local, replaceable contracts. None of the fields mentions a program bill.
-- A sort observation includes all work in fixed-size sort units, with one
-- unit for the call even for the empty range. The budget is a ceiling.
structure SortReport (xs : List Nat) where
  result : List Nat
  same : result.Perm xs
  sorted : result.Pairwise (fun i j => i≤j)
  comparisons : Nat
  other : Nat
  limit : comparisons+other≤(xs.length+1)*(xs.length+1)

theorem sort_result (xs : List Nat) (s : SortReport xs) :
    s.result=ordered xs ∧ s.comparisons+s.other≤sortCharge xs.length := by
  refine ⟨?_,s.limit⟩
  exact List.Perm.eq_of_sorted (le:=fun i j : Nat => i≤j) (fun _ _ _ _ => Nat.le_antisymm)
    s.sorted (nearest_order id xs) (s.same.trans (nearest_perm id xs).symm)
#print axioms sort_result

def binaryResult (x : Vectors) (op : Bool × Vectors) :=
  let l := if op.1 then op.2 else x
  let r := if op.1 then x else op.2
  decide (cmp3 (triple l) (triple r)=.lt)

theorem binary_correct (x : Vectors) (op : Bool × Vectors) :
    let l := if op.1 then op.2 else x
    let r := if op.1 then x else op.2
    (binaryResult x op=true ↔ rushLess l r) ∧
    rushDirected x op≤4*(tupleRead x op.2).2 := by
  intro l r
  refine ⟨decide_eq_true_iff.trans (rushCmpBridge l r).1,?_⟩
  unfold rushDirected
  split
  · rw [(rushTupleOrder x op.2).2.2]; exact rushBinaryCost ..
  · exact rushBinaryCost ..
#print axioms binary_correct

-- Each actual observation may be cheaper than the binary schedule. The
-- value and charge of one call are constrained separately, in both directions.
inductive Reads (x : Vectors) : List (Bool × Vectors) → List (Bool × Nat) → Prop where
  | nil : Reads x [] []
  | next {d ds b n rest} : b=binaryResult x d → n≤rushDirected x d →
      Reads x ds rest → Reads x (d::ds) ((b,n)::rest)

theorem read_results {x : Vectors} {ds log} (h : Reads x ds log) :
    log.map Prod.fst=ds.map (binaryResult x) ∧ log.length=ds.length ∧
    (log.map Prod.snd).sum≤(ds.map (rushDirected x)).sum := by
  induction h with
  | nil => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | next eq le _ ih =>
    simp only [List.map_cons,List.length_cons,List.sum_cons,eq,ih.1,ih.2.1,true_and]
    exact Nat.add_le_add le ih.2.2
#print axioms read_results

-- A public associative-container transition. Identity order is unrestricted
-- before and after the call. An unsuccessful insertion keeps exactly the old
-- live identities, even when the candidate was eagerly constructed.
structure Emplace (j : Job T W) (z : Seed) where
  before : List Seed
  after : List Seed
  second : Bool
  unique : second=true ↔ ∀ y∈before, rushKey j y≠rushKey j z
  change : after.Perm (before++if second then [z] else [])

theorem public_cut (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (r : SetLog j) {p q : List Event} {z : Seed} {b : Bool}
    (cut : traceKeys j a=p++.emplace z b::q)
    (e : Emplace j z) (rep : e.before.Perm (liveNodes p z))
    (log : List (Bool × Nat)) (reads : Reads (seedVectors j z) (directions j a r z) log) :
    e.second=b ∧ inserted j a z=e.second ∧
    e.after.Perm (liveNodes p z++if b then [z] else []) ∧
    log.length≤2*(e.before.length+1) ∧
    (e.after.map (payload j)).sum+(if !b && r.eager z then payload j z else 0)=
      (e.before.map (payload j)).sum+rushCopies b (r.eager z)*payload j z ∧
    2*payload j z+(log.map Prod.snd).sum≤4*signature T.vertices.length := by
  have ok : e.second=b := by
    apply Bool.eq_iff_iff.mpr
    rw [e.unique,insertion_result j cut]
    simp only [rep.mem_iff,rushKey]
    rfl
  obtain ⟨ins,_,_,len,fee,own⟩ := operation j u r cut e.before rep
  obtain ⟨_,n,w⟩ := read_results reads
  have perm := e.change
  rw [ok] at perm
  refine ⟨ok,ins.trans ok.symm,perm.trans (rep.append_right _),n ▸ len,?_,?_⟩
  · rw [rushPermSum (perm.map (payload j))]
    exact own
  · exact Nat.le_trans (Nat.add_le_add_left w _) fee
#print axioms public_cut

-- Turn a public comparison stream into a SetLog. The fallback is only for
-- non-sites in the total function domain. No actual cut can be truncated.
abbrev Stream := (p : List Event) → (z : Seed) → List (Bool × Fin (liveNodes p z).length)

def accept (j : Job T W) (s : Stream) (e : Seed → Bool) : SetLog j where
  calls p z :=
    if (s p z).length ≤ 2*(min (liveNodes p z).length
        (j.adj.kids ((invocation z).center W.robot)).length+1) then s p z else []
  limit := by intro p z; split <;> simp_all
  eager := e

theorem uncut (j : Job T W) (s : Stream) (e : Seed → Bool)
    {p q : List Event} {z : Seed} {b : Bool} (cut : traceKeys j a=p++.emplace z b::q)
    (localBound : (s p z).length≤2*((liveNodes p z).length+1)) :
    (accept j s e).calls p z=s p z := by
  have h := live_length j cut
  simp only [accept,Nat.min_eq_left h,if_pos localBound]
#print axioms uncut

theorem tree_accepted (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (s : Stream) (e : Seed → Bool)
    {p q : List Event} {z : Seed} {b : Bool} (cut : traceKeys j a=p++.emplace z b::q)
    (t : RushTree (Fin (liveNodes p z).length))
    (rep : (rushNodes t).Perm (List.finRange (liveNodes p z).length))
    (ord : rushOrdered (fun i => rushKey j ((liveNodes p z).get i)) t)
    (eq : s p z=(rushWalk (fun i => rushKey j ((liveNodes p z).get i)) (rushKey j z) t).2) :
    (accept j s e).calls p z=s p z ∧
    (rushWalk (fun i => rushKey j ((liveNodes p z).get i)) (rushKey j z) t).1=b := by
  obtain ⟨a,h,_⟩ := rushTreeCut j u cut t rep ord
  exact ⟨uncut j s e cut (by rw [eq]; omega),a⟩
#print axioms tree_accepted

end P2775Temporal.Scan.FinalIntegration.FinalRushBill
