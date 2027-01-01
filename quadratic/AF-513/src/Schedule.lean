import Interpolate
import Batch
namespace Bridge
open Audit Round2

-- paint(end) produces a block of rows and the unexpired queue.
def block (p : Priority) : Nat → Nat → List Event → List (Option Nat) × List Event
  | 0, _, q => ([],q)
  | k+1, i, q =>
    let keep := expire i q
    let tail := block p k (i+1) keep
    (keep.head?.map Event.j :: tail.1,tail.2)

-- C++ outer loop in column order. At a repeated l, block has length zero.
def columns (p : Priority) (n : Nat) : Nat → List Event → List Event → List (Option Nat)
  | i, [], q => (block p (n-i) i q).1
  | i, e::es, q =>
    let b := block p (e.l-i) i q
    b.1 ++ columns p n e.l es (enqueue p e b.2)

theorem paint_gap (p : Priority) (k n i : Nat) (e : Event) (es q : List Event)
    (eq : e.l=i+k) :
    paint p (k+n) i (e::es) q =
      (block p k i q).1 ++ paint p n (i+k) es (enqueue p e (block p k i q).2) := by
  induction k generalizing i q with
  | zero =>
    cases n with
    | zero => simp [paint,block]
    | succ n =>
      have le : e.l ≤ i := by omega
      rw [Nat.zero_add]
      simp only [Nat.add_zero,block,List.nil_append,paint,feed,le,if_true]
  | succ k ih =>
    have gt : ¬e.l ≤ i := by omega
    rw [Nat.succ_add,paint,block]
    simp only [feed,gt,if_false,List.cons_append]
    rw [ih (i+1) (expire i q) (by omega),show i+1+k=i+k.succ by omega]

theorem columns_eq (p : Priority) (n i : Nat) (es q : List Event)
    (ord : es.Pairwise Before) (bounds : ∀ e ∈ es, i ≤ e.l ∧ e.l < n) :
    columns p n i es q = paint p (n-i) i es q := by
  induction es generalizing i q with
  | nil =>
    rw [columns]
    generalize n-i=k
    induction k generalizing i q with
    | zero => rfl
    | succ k ih =>
      simp only [block,paint,feed]
      rw [ih (i+1) (expire i q) (by simp)]
  | cons e es ih =>
    have z := bounds e (by simp)
    obtain ⟨h,t⟩ := List.pairwise_cons.mp ord
    rw [columns,ih _ _ t (fun u m =>
      ⟨(h u m).2.1,(bounds u (List.mem_cons_of_mem _ m)).2⟩)]
    rw [show n-i=(e.l-i)+(n-e.l) by omega,paint_gap _ _ _ _ _ _ _ (by omega),
      show i+(e.l-i)=e.l by omega]

theorem group_order {A : Matrix} {t : Tables} {n m : Nat} {d h : Int}
    (s : TableSpec A n m t) (hd : h ≤ d) (p : Priority) :
    let o := stream t n m d h
    columns p n 0 o.es [] = groupRows p o n := by
  let o := stream t n m d h
  have so := asc_filter (range_sorted m) (fun j => decide (t.h j = h))
  have b : EdgesOK t.D n d 0 0 (bucket t m h) o :=
    edges_ok s h hd _ so (fun j hm => bucket_mem.mp hm) 0 0 (by omega) (by omega)
      (fun _ _ _ => by omega)
  have g : ∀ e ∈ o.es, e.j < m ∧ t.h e.j = h := by
    intro e he
    apply bucket_mem.mp
    rw [← b.ids]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  have ord := event_order s hd o.es (by rw [b.ids]; exact so) b.valid g
  exact columns_eq p n 0 o.es [] ord (fun e m =>
    ⟨Nat.zero_le _,Nat.lt_of_lt_of_le (b.valid e m).ne (b.valid e m).cap⟩)

-- The previous round's final write is exactly the next prev read.
theorem prev_swap {A : Matrix} {n m : Nat} {t : Tables}
    (s : TableSpec A n m t) (p : Priority) (d i : Nat) (hi : i < n) :
    ∃ j, (rounds p t n m (d+1)).prev i = some j ∧ Winner A p t m i d j ∧
      (i,j) ∈ (rounds p t n m (d+1)).calls := by
  obtain ⟨j,eq,b⟩ := (budget_ok s p d).2.2 i hi
  exact ⟨j,eq,b,(rounds_ok s p (d+1)).last i j hi eq⟩

namespace RAM
def Loaded (A : Matrix) (n m : Nat) (xs : Cols) : Prop :=
  ∃ ram, drive (view A n m) 1 n (List.range m) (fun _ => none) = some ram ∧
    Stored ram 1 0 xs

theorem loaded_min {A : Matrix} {n m : Nat} (a : Monge A) (hn : 0 < n) (hm : 0 < m) :
    Loaded A n m (minima A n m).out := by
  have eq : active (view A n m) 1 = view A n m := by funext i j; simp [active]
  have tm : TM (active (view A n m) 1) := by
    rw [eq]; exact view_tm hn hm (rect_of_monge a n m)
  have ne : List.range m ≠ [] := by
    intro e
    have := congrArg List.length e
    simp at this; omega
  rw [minima,if_neg (by omega : ¬(n=0 ∨ m=0))]
  exact drive_ok _ _ _ _ _ (by omega) tm ne (range_sorted m)

theorem batch_tables {b : Batch} (a : Input b) (hn : 2 < b.n) (hm : 3 < b.m) :
    let t := prepare (matrix b) b.n b.m
    Loaded (matrix b) b.n b.m t.arg.out ∧
    Loaded (normT (matrix b) t.lo) b.m b.n t.bottom.out := by
  have z := chain_monge (by omega) (by omega) (a.large hm hn)
  exact ⟨loaded_min z (by omega) (by omega),
    loaded_min (norm_transpose z _) (by omega) (by omega)⟩

#print axioms loaded_min
#print axioms batch_tables
end RAM
#print axioms paint_gap
#print axioms columns_eq
#print axioms group_order
#print axioms prev_swap
end Bridge
