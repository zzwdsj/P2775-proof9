import FriendStoreShift
namespace P2775Temporal.Scan.Phys
structure Row where
  sz : Nat
  v : Mem

def Rep (r : Row) (L : List Label) := r.sz=L.length ∧ Span r.v 0 L
def rejectHit (x : Label) : Option Label → Bool
  | none => false
  | some y => decide (y.2≤x.2)

def cppMin (k : Nat) (x : Label) (hit : Option Label) :=
  let m := if 2≤x.1 ∧ 3≤k-x.1 then x.2 else infCost
  match hit with
  | none => m
  | some y => if 3≤k-y.1 then min m y.2 else m

theorem min_ok (k : Nat) (x : Label) (L : List Label) (le : x.2≤infCost) :
    cppMin k x (firstAt L 2)=threshold infCost k L x := by
  unfold cppMin threshold middleMin
  cases firstAt L 2 <;> simp only <;>
    repeat' first | rfl | omega | rw [← Nat.min_assoc,Nat.min_eq_left le] | split
#print axioms min_ok

def add (r : Row) (k : Nat) (x : Label) : Option Row := do
  let pos ← seek r.v x.1 0 r.sz
  if rejectHit x pos then some r else do
    let hit ← seek r.v 2 0 r.sz
    let m := cppMin k x hit
    if expensive k m x then some r else do
      let (v,j,p) ← compact k m x r.sz 0 0 r.v
      let w ← insertAt v j p x
      some ⟨j+1,w⟩

theorem add_ok {r : Row} {L : List Label} {k : Nat} {x : Label}
    (rep : Rep r L) (ok : RowOK infCost k L) (valid : x.1≤k ∧ x.2≤infCost) :
    ∃ r', add r k x=some r' ∧ Rep r' (rowAdd infCost k L x) ∧
      RowOK infCost k (rowAdd infCost k L x) ∧ r'.sz≤9 := by
  have out := (ok.add valid).1
  suffices ∃ r', add r k x=some r' ∧ Rep r' (rowAdd infCost k L x) by
    obtain ⟨w,e,h⟩ := this
    exact ⟨w,e,h,out,by rw [h.1]; exact out.size⟩
  have rh : rejectHit x (firstAt L x.1)=rejected L x := by
    unfold rejected; cases firstAt L x.1 <;> rfl
  unfold add rowAdd
  rw [rep.1,seek_ok _ rep.2,seek_ok _ rep.2]
  cases e : rejected L x with
  | true => exact ⟨r,by simp [rh,e],by simpa using rep⟩
  | false =>
    let m := threshold infCost k L x
    have mi : cppMin k x (firstAt L 2)=m := min_ok _ _ _ valid.2
    cases f : expensive k m x with
    | true => exact ⟨r,by simp [rh,e,mi,f],by unfold m at f; simpa [f] using rep⟩
    | false =>
      let S := survivors k m L x
      have bound : S.length<9 := (ok.insert valid (by simp [e]) (by unfold m at f; simp [f])).2
      have rising : Rising S := List.Pairwise.filter _ ok.order
      obtain ⟨v,run,span,_⟩ := compact_ok (k:=k) (m:=m) (x:=x) rep.2 (Nat.le_refl _)
      rw [Nat.zero_add] at run
      obtain ⟨w,shifted,stored⟩ := insert_ok (x:=x) span rising bound
      refine ⟨⟨S.length+1,w⟩,?_,?_⟩
      · simp [rh,e,mi,f,run,shifted,S]
      · change Rep _ (if false then L else if expensive k m x then L else place S x)
        simp only [f,Bool.false_eq_true,if_false]
        exact ⟨(place_length S x).symm,stored⟩
#print axioms add_ok
end P2775Temporal.Scan.Phys
