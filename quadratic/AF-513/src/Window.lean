import Marginal
namespace Rows

def cmp (a b : Int) := decide (a ≤ b)
def join (a b : Vec) := List.merge a b cmp

structure Ordered (a : Vec) (o : Int) : Prop where
  asc : a.Pairwise (· ≤ ·)
  range : ∀ x ∈ a, -2000 ≤ x-o ∧ x-o ≤ 2000

theorem join_count (a b : Vec) (k : Int) :
    count (join a b) k = count a k + count b k :=
  (count_perm (List.merge_perm_append cmp) k).trans (count_append a b k)

theorem join_size (a b : Vec) : (join a b).length = a.length+b.length :=
  List.length_merge cmp _ _

theorem empty (o : Int) : Ordered [] o := ⟨by simp,by simp⟩

theorem ordered_join {a b : Vec} {o : Int} (x : Ordered a o) (y : Ordered b o) :
    Ordered (join a b) o := by
  have tr : ∀ i j k, cmp i j = true → cmp j k = true → cmp i k = true := by
    simp [cmp];intros;omega
  have full : ∀ i j, (cmp i j || cmp j i) = true := by simp [cmp];intros;omega
  constructor
  · have ha : a.Pairwise (fun i j => cmp i j = true) := by simpa [cmp] using x.asc
    have hb : b.Pairwise (fun i j => cmp i j = true) := by simpa [cmp] using y.asc
    simpa [join,cmp] using List.sorted_merge tr full a b ha hb
  · intro k m
    rcases List.mem_merge.mp m with z|z
    · exact x.range _ z
    · exact y.range _ z

theorem source {a : Vec} {o : Int} (x : Ordered a o) (cap : a.length ≤ 1000) :
    Source a o := by
  refine ⟨?_,cap,?_⟩
  · intro i j le hj
    by_cases eq : i=j
    · subst j;omega
    have hi : i < a.length := by omega
    simpa [item,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using
      List.pairwise_iff_getElem.mp x.asc i j hi hj (by omega)
  · intro i hi
    simpa [item,List.getElem?_eq_getElem hi] using x.range a[i] (List.getElem_mem hi)

-- Local index zero is units[l]. N counts all remaining units, not just the block.
structure Station where
  pos : Int
  side : Vec
  centres : Vec

abbrev Units := Nat → Station
def both (f : Units) (i : Nat) := join (f i).centres (f i).side
def past (f : Units) : Nat → Vec
  | 0 => []
  | i+1 => join (past f i) (f i).side
def window (f : Units) (i : Nat) : Nat → Vec
  | 0 => []
  | n+1 => join (window f i n) (both f (i+n))
def H (f : Units) : Nat → Nat
  | 0 => 0
  | i+1 => H f i + (f i).centres.length
def F (f : Units) (o : Int) : Nat → Int
  | 0 => 0
  | i+1 => F f o i + ((f i).centres.sum - o*(f i).centres.length)
def mass (f : Units) (i : Nat) := H f i + (past f i).length
def anchor (f : Units) (i : Nat) (k : Int) : Nat := H f i + count (past f i) k

structure Block where
  f : Units
  R : Nat
  N : Nat
  holes : Nat → Int
  tasks : Nat → Int

def origin (b : Block) := (b.f 0).pos
def width (b : Block) (i : Nat) := if i = b.R then 0 else min 6 (b.N-i)
def win (b : Block) (i : Nat) := window b.f i (width b i)
def row (b : Block) (i : Nat) (u : Int) (virt : Bool) : Row :=
  ⟨past b.f i,win b i,origin b,i,u,virt,(b.f i).pos-origin b,
    H b.f i,F b.f (origin b) i,b.holes i,b.tasks i⟩

structure Local (b : Block) : Prop where
  end_le : b.R ≤ b.N
  size : mass b.f b.N ≤ 1000
  units : ∀ i, i < b.N → Ordered (b.f i).side (origin b) ∧ Ordered (b.f i).centres (origin b)

theorem mass_window (f : Units) (i n : Nat) :
    mass f i + (window f i n).length = mass f (i+n) := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    rw [window,join_size,both,join_size,Nat.add_succ]
    unfold mass at *
    rw [H,past,join_size];omega

theorem mass_mono (f : Units) {i j : Nat} (le : i ≤ j) : mass f i ≤ mass f j := by
  have h := mass_window f i (j-i)
  rw [show i+(j-i)=j by omega] at h;omega

-- A centre adds one compulsory rank whatever the threshold. Side whites
-- are inserted at their actual prices. This also works for an empty unit.
theorem anchor_window (f : Units) (i n : Nat) (k : Int) :
    anchor f i k + count (window f i n) k ≤ anchor f (i+n) k := by
  induction n with
  | zero => simp [window,count]
  | succ n ih =>
    rw [window,join_count,both,join_count,Nat.add_succ]
    unfold anchor at *
    rw [H,past,join_count]
    have := count_le (f (i+n)).centres k
    omega

theorem anchor_mono (f : Units) {i j : Nat} (le : i ≤ j) (k : Int) :
    anchor f i k ≤ anchor f j k := by
  have h := anchor_window f i (j-i) k
  rw [show i+(j-i)=j by omega] at h;omega

variable {b : Block}
theorem past_ok (a : Local b) (i : Nat) (le : i ≤ b.N) :
    Ordered (past b.f i) (origin b) := by
  induction i with
  | zero => exact empty _
  | succ i ih => exact ordered_join (ih (by omega)) (a.units i le).1

theorem win_ok (a : Local b) (i n : Nat) (le : i+n ≤ b.N) :
    Ordered (window b.f i n) (origin b) := by
  induction n with
  | zero => exact empty _
  | succ n ih =>
    have u := a.units (i+n) (by omega)
    exact ordered_join (ih (by omega)) (ordered_join u.2 u.1)

theorem row_ok (a : Local b) {i : Nat} (le : i ≤ b.R) {u : Int} {virt : Bool}
    (pos : 0 < u) (range : virt = true → 33 ≤ u ∧ u ≤ 32 + ((win b i).length : Int)) :
    Good (row b i u virt) := by
  have end_le := a.end_le
  have sz := a.size
  have hi : i ≤ b.N := by omega
  have cap : i + width b i ≤ b.N := by unfold width;split <;> omega
  have tot := mass_window b.f i (width b i)
  have := mass_mono b.f cap
  have x : (past b.f i).length ≤ mass b.f i := by unfold mass;omega
  have old := source (past_ok a i hi) (by omega)
  have new := source (win_ok a _ _ cap) (by omega)
  exact ⟨old,new,pos,range⟩

#print axioms join_count
#print axioms join_size
#print axioms empty
#print axioms ordered_join
#print axioms source
#print axioms mass_window
#print axioms mass_mono
#print axioms anchor_window
#print axioms anchor_mono
#print axioms past_ok
#print axioms win_ok
#print axioms row_ok
end Rows
