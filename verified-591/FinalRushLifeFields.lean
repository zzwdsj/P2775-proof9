import FinalRushLifeOther
namespace P2775Temporal.Scan.FinalIntegration.FinalRushLife
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushOwners
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- A block is constructed once, retained through a gap and retired once.
-- Its head is the most recently constructed owner. Repeating names
-- designate distinct array elements by stack position.
structure BlockLife where
  cap : Nat
  start : List Act
  stop : List Act
  mid : Heap

def Sound (x : BlockLife) :=
  Scope x.cap [] x.start x.mid ∧ Scope x.cap x.mid x.stop []

def combine (x y : BlockLife) : BlockLife :=
  ⟨x.cap+y.cap,x.start++y.start,y.stop++x.stop,y.mid++x.mid⟩

theorem combined {x y : BlockLife} (a : Sound x) (b : Sound y) : Sound (combine x y) := by
  have le : used x.mid≤x.cap := by
    have g := (micro_scope a.2).start
    rwa [bound,baseSize_eq] at g
  have h : y.cap+used x.mid≤x.cap+y.cap := by omega
  exact ⟨(a.1.raise (Nat.le_add_right _ _)).join ((frame b.1 x.mid).raise h),
    ((frame b.2 x.mid).raise h).join (a.2.raise (Nat.le_add_right _ _))⟩
#print axioms combined

def blocks : List BlockLife → BlockLife
  | [] => ⟨0,[],[],[]⟩
  | x::xs => combine x (blocks xs)

theorem block_list {α : Type} (xs : List α) (f : α → BlockLife)
    (ok : ∀ i∈xs, Sound (f i)) :
    let b := blocks (xs.map f)
    Sound b ∧ b.cap=(xs.map fun i => (f i).cap).sum ∧
      b.start=xs.flatMap (fun i => (f i).start) ∧
      b.stop=xs.reverse.flatMap (fun i => (f i).stop) := by
  induction xs with
  | nil => exact ⟨⟨.nil (Nat.le_refl _),.nil (Nat.le_refl _)⟩,rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨s,n,p,q⟩ := ih (fun i m => ok i (.tail _ m))
    refine ⟨combined (ok x (.head _)) s,?_,?_,?_⟩
    all_goals simp only [List.map_cons,blocks,combine,List.sum_cons,List.reverse_cons,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,n,p,q]
#print axioms block_list

def array (x : Name) (n : Nat) : BlockLife :=
  ⟨n,[.make x n],[.drop x (bulk n)],[(x,bulk n)]⟩

theorem array_ok (x : Name) (n : Nat) : Sound (array x n) :=
  ⟨.step (.make _ _ (Nat.le_of_eq (Nat.zero_add n))) (.nil (Nat.le_refl _)),
   .step (.drop _ _ (Nat.le_refl _) (local_life n 0).2.1) (.nil (Nat.zero_le _))⟩
#print axioms array_ok

def sidePair (j : Job T W) (a : ForwardTables) (i : Nat) : BlockLife :=
  let c := (binsAt j i (fun v => !W.holes v)).length
  let f := (binsAt j i W.holes).length
  ⟨sideStore j i,pairStart++fillActs (BucketTrace W.holes (sideTrace j a i)) 0 0,
    pairEnd c f,routedHeap [] c f⟩

def sideArray (j : Job T W) (a : ForwardTables) :=
  blocks ((List.range (a.D+1)).reverse.map (sidePair j a))

def Retained (b : BlockLife) :=
  ReplayH b.cap [] (b.start.flatMap atoms) (liftH b.mid) ∧
  ReplayH b.cap (liftH b.mid) (b.stop.flatMap atoms) [] ∧
  ∀ p q, (b.start++b.stop).flatMap atoms=p++q → ∃ m, Between b.cap p q m

theorem retained {b : BlockLife} (h : Sound b) : Retained b := by
  have r := micro_scope (h.1.join h.2)
  exact ⟨micro_scope h.1,micro_scope h.2,fun p q cut => r.split p q cut⟩
#print axioms retained

def SideProof (j : Job T W) (a : ForwardTables) :=
  ∀ i, i≤a.D →
    let xs := BucketTrace W.holes (sideTrace j a i)
    let c := (binsAt j i (fun v => !W.holes v)).length
    let k := (binsAt j i W.holes).length
    Scope (sideStore j i) (routedHeap [] 0 0) (fillActs xs 0 0) (routedHeap [] c k)

theorem side_array (j : Job T W) (h : SideProof j a) :
    let x := sideArray j a
    Sound x ∧ x.cap=((List.range (a.D+1)).map (sideStore j)).sum ∧
      x.stop=(List.range (a.D+1)).flatMap (fun i => (sidePair j a i).stop) := by
  have ok (i : Nat) (m : i∈(List.range (a.D+1)).reverse) : Sound (sidePair j a i) := by
    have le := List.mem_range.mp (List.mem_reverse.mp m)
    exact ⟨(bin_open _).join (h i (by omega)),bin_close (by simp only [sidePair,sideStore]; omega)⟩
  obtain ⟨s,k,_,r⟩ := block_list _ _ ok
  rw [List.reverse_reverse] at r
  have rev (l : List Nat) : (l.reverse.map (sideStore j)).sum=(l.map (sideStore j)).sum := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.reverse_cons,List.map_append,sum_append,ih]
      simp [Nat.add_comm]
  exact ⟨s,k.trans (rev _),r⟩
#print axioms side_array

def adjacencyRows (I : InputTree) :=
  blocks ((List.range I.n).map fun i => array .graph (I.g i).length)

theorem graph_rows (I : InputTree) :
    let x := adjacencyRows I
    Retained x ∧ x.cap=inputSlots I.adjacency ∧
      x.start=(List.range I.n).flatMap (fun i => [.make .graph (I.g i).length]) ∧
      x.stop=(List.range I.n).reverse.flatMap
        (fun i => [.drop .graph (bulk (I.g i).length)]) := by
  obtain ⟨s,k,r,t⟩ := block_list (List.range I.n) (fun i => array .graph (I.g i).length)
    (fun _ _ => array_ok ..)
  exact ⟨retained s,k,r,t⟩
#print axioms graph_rows

-- The fixed allocations remain distinct even if their shapes agree.
def solverFixed (j : Job T W) (a : ForwardTables) :=
  combine (array .side (a.D+1)) (combine (array .tasks (a.D+2))
    (combine (array .holes (a.D+2)) (combine (sideArray j a) (array .loc (whereSize a)))))

theorem solver_fields (j : Job T W) (h : SideProof j a) (f : FieldProof j a) :
    Retained (solverFixed j a) ∧
    (solverFixed j a).cap=(a.D+1)+2*(a.D+2)+
      ((List.range (a.D+1)).map (sideStore j)).sum+whereSize a ∧
    ReplayH (2*((a.D+1)*(a.n+1))+(a.n+1)) []
      (((setupBody j a).flatMap tables ++ endSolver.flatMap (releaseLB a)).flatMap atoms) [] := by
  obtain ⟨s,g,_⟩ := side_array j h
  refine ⟨retained (combined (array_ok ..) (combined (array_ok ..) (combined (array_ok ..)
    (combined s (array_ok ..))))),?_,micro_scope f.2.2.2.1⟩
  simp only [solverFixed,combine,array,g]
  omega
#print axioms solver_fields

end P2775Temporal.Scan.FinalIntegration.FinalRushLife
