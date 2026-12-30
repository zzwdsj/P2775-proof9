import FinalIntegrationReturnScope
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def binVec (n : Nat) := Phys.fresh 0 n
def routedHeap (s : Heap) (i j : Nat) : Heap :=
  (.locked,binVec j)::(.ready,binVec i)::s

def fillActs : List (Bool × Nat) → Nat → Nat → List Act
  | [],_,_ => []
  | (true,_)::xs,i,j => .append .ready (binVec i) 1 :: fillActs xs (i+1) j
  | (false,_)::xs,i,j => .append .locked (binVec j) 1 :: fillActs xs i (j+1)

def moves (n : Nat) := n+2*(binVec n).moved

theorem bin_bounds (i : Nat) : (binVec i).cap≤2*i ∧
    moves i+actCost (.append .ready (binVec i) 1)=moves (i+1) ∧
    1+moves i+actCost (.drop .locked (binVec i))=life 0 i := by
  have q := local_life 0 i
  have h := (fresh_one 0 i).2
  have e := (append_life (bulk 0) i (Nat.le_refl _)).2
  have d := q.2.2.2.2
  change consumed _+2*0=i+2*(Phys.fresh 0 i).moved at e
  simp only [moves,binVec,actCost]
  exact ⟨by simpa using q.2.2.2.1,by omega,by omega⟩
#print axioms bin_bounds

theorem fill_scope (xs : List (Bool × Nat)) (s : Heap) (i j K : Nat)
    (ok : used s+4*(i+(selectRow true xs).length)+4*(j+(selectRow false xs).length)≤K) :
    let R := i+(selectRow true xs).length
    let L := j+(selectRow false xs).length
    Scope K (routedHeap s i j) (fillActs xs i j) (routedHeap s R L) ∧
    amount (fillActs xs i j)+moves i+moves j=moves R+moves L := by
  induction xs generalizing i j with
  | nil =>
    have := (bin_bounds i).1
    have := (bin_bounds j).1
    simp only [selectRow,List.filterMap_nil,List.length_nil,Nat.add_zero,fillActs] at ok ⊢
    exact ⟨.nil (by simp only [routedHeap,used_cons]; omega),by simp [amount]⟩
  | cons x xs ih =>
    obtain ⟨f,x⟩ := x
    have a := (bin_bounds i).1
    have b := (bin_bounds j).1
    cases f <;> simp [selectRow,fillActs] at ok ⊢
    · obtain ⟨r,h⟩ := ih i (j+1) (by unfold selectRow; omega)
      unfold selectRow at r h
      rw [show ∀ n, j+1+n=j+(n+1) by intro; omega] at r h
      refine ⟨.step (.grow _ _ _ _ ?_ (fresh_one 0 j).1) r,?_⟩
      · simp only [used_cons]; omega
      · change actCost (.append .ready (binVec j) 1)+amount _+_+_=_
        have := (bin_bounds j).2.1
        omega
    · obtain ⟨r,h⟩ := ih (i+1) j (by unfold selectRow; omega)
      unfold selectRow at r h
      rw [show ∀ n, i+1+n=i+(n+1) by intro; omega] at r h
      refine ⟨.step (.below _ _ _ _ _ _ ?_ ?_ (fresh_one 0 i).1) r,?_⟩
      · simp only [used_cons]; omega
      · change (binVec i).cap≤_; omega
      · change actCost (.append .ready (binVec i) 1)+amount _+_+_=_
        have := (bin_bounds i).2.1
        omega
#print axioms fill_scope

def gridActs (xs : List (Bool × Nat)) :=
  let R := (selectRow true xs).length
  let L := (selectRow false xs).length
  [Act.make .ready 0,.make .locked 0] ++ fillActs xs 0 0 ++
    prefixActs .A R ++ prefixActs .L L ++
    [.drop .L (Phys.fresh 1 L),.drop .A (Phys.fresh 1 R),
     .drop .locked (binVec L),.drop .ready (binVec R)]

theorem grid_scope (xs : List (Bool × Nat)) (s : Heap) (K : Nat)
    (ok : used s+gridSpace (selectRow true xs).length (selectRow false xs).length≤K) :
    let R := (selectRow true xs).length
    let L := (selectRow false xs).length
    Scope K s (gridActs xs) s ∧
    amount (gridActs xs)=life 0 R+life 0 L+prefixCharge R+prefixCharge L := by
  intro R L
  change used s+gridSpace R L≤K at ok
  unfold gridSpace at ok
  have r := fill_scope xs s 0 0 K (by change used s+4*(0+R)+4*(0+L)≤K; omega)
  simp only [Nat.zero_add] at r
  have g : used (routedHeap s R L)≤used s+4*R+4*L := by
    have := (bin_bounds R).1
    have := (bin_bounds L).1
    simp only [routedHeap,used_cons]; omega
  let t := routedHeap s R L
  have b : used t≤used s+4*R+4*L := g
  have a := prefix_scope .A R t K (by omega)
  let w : Heap := (.A,Phys.fresh 1 R)::t
  have c : used w≤used t+prefixLive R := a.2.1
  have l := prefix_scope .L L w K (by omega)
  have start : Scope K s [.make .ready 0,.make .locked 0] (routedHeap s 0 0) :=
    .step (.make _ _ (by omega)) (.step (.make _ _ (by simp only [used_cons,bulk]; omega))
      (.nil (by simp only [routedHeap,used_cons,binVec,Phys.fresh,Vec.batch,bulk]; omega)))
  constructor
  · have d := l.2.1
    have e : used ((.ready,binVec R)::s)≤K := by rw [used_cons]; have := (bin_bounds R).1; omega
    exact (((start.join r.1).join a.1).join l.1).join
      (.step (.drop _ _ (Nat.le_trans d (by omega)) (local_life 1 L).2.1)
        (.step (.drop _ _ (by change used w≤K; omega) (local_life 1 R).2.1)
          (.step (.drop _ _ (by change used t≤K; omega) (local_life 0 L).2.1)
            (.step (.drop _ _ e (local_life 0 R).2.1) (.nil (by omega))))))
  · have f : amount (fillActs xs 0 0)+0+0=moves R+moves L := r.2
    have i := (bin_bounds L).2.2
    have j : 1+moves R+actCost (.drop .ready (binVec R))=life 0 R := (bin_bounds R).2.2
    have h := a.2.2
    have k := l.2.2
    simp only [gridActs,amount_append]
    change 2+amount _+amount (prefixActs .A R)+amount (prefixActs .L L)+
      (actCost (.drop .L (Phys.fresh 1 L))+(actCost (.drop .A (Phys.fresh 1 R))+
      (actCost (.drop .locked (binVec L))+(actCost (.drop .ready (binVec R))+0))))=_
    omega
#print axioms grid_scope

end P2775Temporal.Scan.FinalIntegration
