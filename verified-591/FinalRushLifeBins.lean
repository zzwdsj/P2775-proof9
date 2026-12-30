import FinalRushLifeCut
namespace P2775Temporal.Scan.FinalIntegration.FinalRushLife
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushOwners
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- ready and locked are the existing two independent bucket identifiers.
-- For Branches these denote h[0],h[1] in the enclosing object's own heap.
def pairStart : List Act := [.make .ready 0,.make .locked 0]
def pairEnd (c f : Nat) : List Act := [.drop .locked (binVec f),.drop .ready (binVec c)]
def pairSort (c f : Nat) : List Atom := [.sort .ready c,.sort .locked f]
def bins (c f : Nat) := liftH (routedHeap [] c f)

theorem bin_open (k : Nat) : Scope k [] pairStart (routedHeap [] 0 0) :=
  .step (.make _ _ (Nat.zero_le _)) (.step (.make _ _ (Nat.zero_le _)) (.nil (Nat.zero_le _)))
#print axioms bin_open

theorem bin_close {k c f : Nat} (le : 2*c+2*f≤k) :
    Scope k (routedHeap [] c f) (pairEnd c f) [] := by
  have a := (bin_bounds c).1
  have b := (bin_bounds f).1
  refine .step (.drop _ _ ?_ (local_life 0 f).2.1)
    (.step (.drop _ _ ?_ (local_life 0 c).2.1) (.nil (Nat.zero_le _)))
  all_goals simp only [used_cons]; change _≤k; simp only [show used []=0 from rfl]; omega
#print axioms bin_close

theorem bin_sort {k c f : Nat} (le : 2*c+2*f+max c f+1≤k) :
    ReplayH k (bins c f) (pairSort c f) (bins c f) := by
  have a := (bin_bounds c).1
  have b := (bin_bounds f).1
  have g : size (bins c f)+max c f+1≤k := by
    rw [bins,baseSize_eq,routedHeap,used_cons,used_cons]
    change _+(_+0)+_+_≤_
    omega
  have s : bound k (bins c f) := by unfold bound; omega
  have x (i : Nat) : (arena (binVec i)).used=i := by
    simpa [arena,binVec] using (local_life 0 i).2.2.1
  have rc := Step.sort (k:=k) [(Name.locked,arena (binVec f))] .ready [] (arena (binVec c))
    (by change size (bins c f)+_+1≤k; rw [x]; omega)
  have rf := Step.sort (k:=k) [] .locked [(Name.ready,arena (binVec c))] (arena (binVec f))
    (by change size (bins c f)+_+1≤k; rw [x]; omega)
  rw [x] at rc rf
  exact .cons s rc (.cons s rf (.nil s))
#print axioms bin_sort

def groupLimit (n : Nat) := 2+8*n+2*(n+1)
def occCount (A : Holes) (l : List Mark) := (l.filterMap (depth fun u => !A u)).length
def freeCount (A : Holes) (l : List Mark) := (l.filterMap (depth A)).length
def opening (A : Holes) (l : List Mark) :=
  (pairStart++fillActs (BucketTrace A l) 0 0).flatMap atoms ++
    pairSort (occCount A l) (freeCount A l)
def closing (A : Holes) (l : List Mark) :=
  (pairEnd (occCount A l) (freeCount A l)).flatMap atoms

def GroupRun (n : Nat) (A : Holes) (l : List Mark) :=
  let h := bins (occCount A l) (freeCount A l)
  ReplayH (groupLimit n) [] (opening A l) h ∧
  ReplayH (groupLimit n) h (closing A l) [] ∧
  ∀ x y, opening A l++closing A l=x++y → ∃ m, Between (groupLimit n) x y m

theorem group_run {n A l} (g : GroupLife n A l) : GroupRun n A l := by
  obtain ⟨c,f,fill,_⟩ := g
  let k := groupLimit n
  have a := micro_scope ((bin_open k).join (fill.raise (by unfold k groupLimit; omega)))
  have b := bin_sort (k:=k) (c:=occCount A l) (f:=freeCount A l)
    (by unfold occCount freeCount k groupLimit; omega)
  have r := a.cat b
  have s := micro_scope (bin_close (k:=k) (c:=occCount A l) (f:=freeCount A l)
    (by unfold occCount freeCount k groupLimit; omega))
  exact ⟨r,s,fun x y e => (r.cat s).split x y e⟩
#print axioms group_run

-- Keep both vectors alive across the body. A rejected candidate still
-- constructs peer and finishes it before inner.
def YLife (j : Job T W) (z : Seed) (b : Bool) :=
  let n := T.vertices.length
  let inner := rootTrace j.adj W.holes "inner" (tip z) none
  let peer := rootTrace j.adj W.holes "peer" ((invocation z).center W.robot) (some (tip z))
  GroupRun n W.holes inner ∧
    (if b then GroupRun n W.holes peer else
      ReplayH (groupLimit n) [] ((pairStart++pairEnd 0 0).flatMap atoms) [])

theorem y_life (j : Job T W) (h : SeenScopes j a) {p q z b}
    (cut : traceKeys j a=p++.emplace z b::q) : YLife j z b := by
  obtain ⟨_,i,g⟩ := h.2.1 _ _ _ _ cut
  refine ⟨group_run i,?_⟩
  split
  · exact group_run (g ‹_›)
  · exact micro_scope ((bin_open _).join (bin_close (Nat.zero_le _)))
#print axioms y_life

theorem three_slots {n : Nat} {x y z : Mem} (a : bound (groupLimit n) x)
    (b : bound (groupLimit n) y) (c : bound (groupLimit n) z) :
    size x+size y+size z≤branchSpace n := by
  unfold bound groupLimit at *
  unfold branchSpace
  omega
#print axioms three_slots

end P2775Temporal.Scan.FinalIntegration.FinalRushLife
