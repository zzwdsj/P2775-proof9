import AFDenseRows
namespace P2775Temporal.AFBridge

-- Predecessor of capped reach when it is not final station has a next
-- station strictly beyond reach. The cap D-1 cannot bind in this case.
theorem parking_strong_step (k D p q succ final : Nat)
    (k8 : 8≤k) (nf : q<final) (fD : final<D)
    (next : q<succ ∧ succ≤final)
    (beyond : min (D-1) (p+k-3)<succ)
    (gap : 8*(succ-q)<k) : k≤2*(q-p) := by omega

inductive StrongSeq (k : Nat) : Nat→Nat→Nat→Prop
  | one (p : Nat) : StrongSeq k p p 1
  | push {a b c len : Nat} : StrongSeq k a b len → k≤2*(c-b)→b≤c→StrongSeq k a c (len+1)

theorem parking_seq_distance (k a b len : Nat) (h : StrongSeq k a b len) :
    a≤b ∧ 1≤len ∧ k*(len-1)≤2*(b-a) := by
  induction h with
  | one=>simp
  | @push b c len g step le ih=>
    have d:=ih.2.2
    have pos:=ih.2.1
    refine ⟨by omega,by omega,?_⟩
    rw [show len+1-1=(len-1)+1 by omega,Nat.mul_add,Nat.mul_one]
    omega

theorem parking_row_work (k D a b len : Nat)
    (h : StrongSeq k a b len) (bd : b≤D) :
    k*(len+1)≤2*k+2*D := by
  have e:=parking_seq_distance k a b len h
  rw [show len+1=(len-1)+2 by omega,Nat.mul_add]
  omega

theorem parking_total_cells (k D : Nat) (kp : 0<k) (lens : List Nat)
    (size : lens.length≤k) (rows : ∀ len∈lens,k*len≤2*k+2*D) :
    lens.sum≤2*k+2*D := by
  have e:=map_sum_mono lens (fun len=>k*len) (fun _=>2*k+2*D) rows
  rw [map_sum_mul,List.map_id'] at e
  have sumConst (xs : List Nat) : (xs.map (fun _=>2*k+2*D)).sum=(2*k+2*D)*xs.length := by
    induction xs with
    | nil=>simp
    | cons x xs ih=>simp [ih,Nat.mul_add]; omega
  rw [sumConst] at e
  have q:=Nat.le_trans e (Nat.mul_le_mul_left (2*k+2*D) size)
  rw [Nat.mul_comm (2*k+2*D) k] at q
  exact Nat.le_of_mul_le_mul_left q kp
#print axioms parking_strong_step
#print axioms parking_seq_distance
#print axioms parking_row_work
#print axioms parking_total_cells

def predecessor (u : Nat) : List Nat→Nat
  | []=>0
  | a::xs=> if a≤u then max a (predecessor u xs) else predecessor u xs

theorem predecessor_bound (u : Nat) (xs : List Nat) :
    predecessor u xs≤u ∧ ∀ a∈xs,a≤u→a≤predecessor u xs := by
  induction xs with
  | nil=>simp [predecessor]
  | cons a xs ih=>
    unfold predecessor
    split
    · rename_i au
      refine ⟨by omega,?_⟩
      intro b m le
      rcases List.mem_cons.mp m with rfl|m
      · omega
      · have e:=ih.2 b m le; omega
    · rename_i au
      refine ⟨ih.1,?_⟩
      intro b m le
      rcases List.mem_cons.mp m with rfl|m
      · omega
      · exact ih.2 b m le

theorem predecessor_member (u : Nat) (xs : List Nat) (h : 0∈xs) :
    predecessor u xs∈xs := by
  have q : predecessor u xs=0 ∨ predecessor u xs∈xs := by
    clear h
    induction xs with
    | nil=>simp [predecessor]
    | cons a xs ih=>
      unfold predecessor
      split
      · rw [Nat.max_def]
        split
        · rcases ih with z|m
          · exact Or.inl z
          · exact Or.inr (List.mem_cons_of_mem _ m)
        · exact Or.inr (by simp)
      · rcases ih with z|m
        · exact Or.inl z
        · exact Or.inr (List.mem_cons_of_mem _ m)
  rcases q with z|m
  · simpa [z] using h
  · exact m

theorem predecessor_next_gt (u : Nat) (xs : List Nat) (q r : Nat)
    (p : q=predecessor u xs) (m : r∈xs) (gt : q<r) : u<r := by
  have e:=(predecessor_bound u xs).2 r m
  omega

theorem predecessor_strong_step (k D p q r final : Nat) (xs : List Nat)
    (k8 : 8≤k) (fD : final<D)
    (eq : q=predecessor (min (D-1) (p+k-3)) xs)
    (m : r∈xs) (next : q<r ∧ r≤final)
    (gap : 8*(r-q)<k) : k≤2*(q-p) := by
  have e:=predecessor_next_gt _ xs q r eq m next.1
  exact parking_strong_step k D p q r final k8 (by omega) fD next e gap

#print axioms predecessor_bound
#print axioms predecessor_member
#print axioms predecessor_next_gt
#print axioms predecessor_strong_step

end P2775Temporal.AFBridge