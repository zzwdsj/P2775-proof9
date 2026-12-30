import ReverseFill
namespace P2775Temporal
namespace Scan

-- q=0 remains the initialized zero. The source reads only the row below.
def writeLB (cap : Nat) (below : Nat → Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,q => if q=k+1 then q+below (q-cap) else writeLB cap below k q

theorem write_read (cap : Nat) (below : Nat → Nat) (zero : below 0=0) (n q : Nat)
    (hi : q≤n) : writeLB cap below n q=q+below (q-cap) := by
  induction n with
  | zero => simp [show q=0 by omega,writeLB,zero]
  | succ k ih =>
    rw [writeLB]
    split
    · rfl
    exact ih (by omega)
#print axioms write_read

def fillLB (n D : Nat) (cap : Nat → Nat) :=
  backFill (fun _ => 0) (fun i below => writeLB (cap i) below n) 0 D

theorem fill_read (n D : Nat) (cap : Nat → Nat) (r : Nat → Layer) (v : Layer → Nat)
    (step : ∀ j, j<D → cap j=v (r (j+1))) (i q : Nat) (hi : q≤n) :
    fillLB n D cap i q=lb v (tailLayers r D (i+1)) q := by
  suffices ∀ k i q, D-i=k → q≤n →
      fillLB n D cap i q=lb v ((List.range' (i+1) k).map r) q by
    simpa [tailLayers] using this (D-i) i q rfl hi
  intro k
  induction k with
  | zero =>
    intro j x e _
    unfold fillLB
    rw [back_read _ _ _ _ j (by omega),if_neg (by omega)]
    rfl
  | succ k ih =>
    intro j x e h
    have lt : j<D := by omega
    have eq : D-(j+1)=k := by omega
    have z := ih (j+1) 0 eq (Nat.zero_le _)
    rw [lb_zero] at z
    unfold fillLB at z ⊢
    rw [back_read _ _ _ _ j (by omega),if_pos (by omega),write_read _ _ z _ _ h,
      step j lt,List.range'_succ,List.map_cons,lb]
    exact congrArg (x+·) (ih (j+1) _ eq (by omega))
#print axioms fill_read

def roomAt (D : Nat) (r : Nat → Layer) (v : Layer → Nat) (extra : Bool) (i : Nat) :=
  let a := suffixCells D (fun j => v (r j))
  a (i+1)-a (i+2)+(if extra ∧ i=0 then 1 else 0)

def tableLower (n D : Nat) (r : Nat → Layer) (i : Nat) (t : EntryState) :=
  let T := fillLB n D (roomAt D r targets false)
  let H := fillLB n D (roomAt D r holes true)
  if 0≤t.b then T i (t.a+t.l+t.b.toNat)
  else T i (t.a+t.l)+H i (-t.b).toNat

theorem table_lower (n D : Nat) (r : Nat → Layer) (idx : ∀ j, j≤D → (r j).idx=j)
    (i : Nat) (t : EntryState) (p : right t≤n) (q : left t≤n) :
    tableLower n D r i t=lower (tailLayers r D (i+1)) t := by
  have task (j : Nat) (h : j<D) : roomAt D r targets false j=targets (r (j+1)) := by
    simp only [roomAt,suffix_diff D (j+1) _ h]
    simp
  have hole (j : Nat) (h : j<D) : roomAt D r holes true j=holeRoom (r (j+1)) := by
    simp only [roomAt,suffix_diff D (j+1) _ h,holeRoom,extraHole,idx _ h]
    simp
  rw [tableLower,lower_cpp]
  split
  · exact fill_read n D _ r _ task i _ p
  rw [fill_read n D _ r _ task i (t.a+t.l) (by unfold right at p; omega),
      fill_read n D _ r _ hole i (-t.b).toNat q]
#print axioms table_lower
end Scan
end P2775Temporal
