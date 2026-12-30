import CostFinalCollect
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}

-- fold over path events, retaining capacity across every failed call
def lineStep (v : Vec) : Tick → Vec
  | .enter _ => v.push
  | .pop => {v with size := v.size-1}
  | _ => v

def lineVec (l : List Tick) := l.foldl lineStep ⟨0,0,0⟩

theorem line_fold (l : List Tick) (v : Vec) (ok : v.size≤v.cap) :
    let r := l.foldl lineStep v
    r.size≤r.cap ∧ r.size≤v.size+(starts l).length ∧
    r.cap≤max v.cap (2*(v.size+(starts l).length)) ∧
    r.moved+v.cap≤v.moved+r.cap ∧ v.cap≤r.cap := by
  induction l generalizing v with
  | nil => simp [starts,ok]; omega
  | cons x l ih =>
    have step : (lineStep v x).size≤(lineStep v x).cap := by
      cases x <;> simp only [lineStep,Vec.push] <;> first | omega | split <;> simp only <;> omega
    have h := ih _ step
    cases x <;> simp only [List.foldl_cons,lineStep,starts,List.filterMap_cons,List.length_cons] at h ⊢
    · unfold Vec.push at *
      split at h <;> rename_i e <;> simp only [e,if_true,if_false] at h ⊢ <;> omega
    all_goals omega
#print axioms line_fold

theorem line_buffers (j : Job T W) (p : Nat) (l r : List Tick)
    (e : pathTicks j.adj.g T.root (T.vertices.length+T.vertices.length) W.robot p []=l++r) :
    let v := lineVec l
    v.size≤v.cap ∧ v.cap≤2*T.vertices.length ∧ v.moved≤2*(starts l).length ∧
    (∀ a b, l=a++b → (lineVec a).cap+v.cap≤4*T.vertices.length) := by
  intro v
  have h := (early_path j p l r e).2.2.1
  have z := line_fold l ⟨0,0,0⟩ (Nat.le_refl _)
  simp only [v,lineVec] at *
  refine ⟨by omega,by omega,by omega,?_⟩
  intro a b eq
  have q := line_fold a ⟨0,0,0⟩ (Nat.le_refl _)
  have total := h
  dsimp only at q
  rw [eq,starts,List.filterMap_append,List.length_append] at h
  unfold starts at q
  omega
#print axioms line_buffers

-- Copy 'a' elements into exact capacity and append 'b' elements.
-- Relocation charges both materialization and release of the old element.
def fresh (a b : Nat) := (Vec.mk a a 0).batch b
def life (a b : Nat) := 2+2*(a+b)+2*(fresh a b).moved
def overlap (a i k : Nat) := (fresh a i).cap+(fresh a k).cap

theorem vector_life (a b : Nat) :
    life a b≤6*(a+b)+2 ∧
    ∀ i k, i≤b → k≤b → overlap a i k≤4*(a+b) := by
  have h := grow ⟨a,a,0⟩ b (Nat.le_refl _)
  refine ⟨by unfold life fresh; dsimp only at h; omega,?_⟩
  intro i k u v
  have x := grow ⟨a,a,0⟩ i (Nat.le_refl _)
  have y := grow ⟨a,a,0⟩ k (Nat.le_refl _)
  dsimp only at x y
  unfold overlap fresh
  omega
#print axioms vector_life

-- Separate by-value argument, sorted scratch/recursion, returned prefix
-- with its initial zero, and the loop including its unsuccessful test.
def prefixFee (m : Nat) := life m 0+sortCharge m+life 1 m+(m+1)
def prefixLive (m : Nat) := m+(m+1)+4*(1+m)

theorem prefix_life (m : Nat) :
    prefixFee m≤sortCharge m+16*(m+1) ∧
    ∀ i k, i≤m → k≤m → m+(m+1)+overlap 1 i k≤prefixLive m := by
  have a := (vector_life m 0).1
  have b := vector_life 1 m
  refine ⟨by unfold prefixFee; omega,?_⟩
  intro i k u v
  exact Nat.add_le_add_left (b.2 i k u v) _
#print axioms prefix_life

-- An arbitrary split into discarded suffix and remaining live elements.
-- Charge every destructor once at production, including the final clear.
def batchFee (c : Caps) (b : Batch) (trim : Nat) :=
  let v := buffers c b
  22*(b.1+2*v.1.moved+b.1)+5*(b.2+2*v.2.moved+ (b.2-trim)+min trim b.2)+
    b.1+3*b.2+4

theorem batch_fee (c : Caps) (b : Batch) (trim : Nat) :
    batchFee c b trim≤2*work c b := by
  dsimp only [batchFee,work]
  omega
#print axioms batch_fee

def releaseFee : Caps → List Batch → List Nat → Nat
  | _,[],_ => 0
  | c,b::bs,ts => batchFee c b (ts.headD 0)+releaseFee (retained c b) bs ts.tail

theorem release_fee (c : Caps) (bs : List Batch) (ts : List Nat) :
    releaseFee c bs ts≤2*(travel c bs).2 := by
  induction bs generalizing c ts with
  | nil => simp [travel,releaseFee]
  | cons b bs ih =>
    rw [releaseFee,travel]
    have := batch_fee c b (ts.headD 0)
    have := ih (retained c b) ts.tail
    dsimp only
    omega
#print axioms release_fee
end P2775Temporal.Scan.Phys
