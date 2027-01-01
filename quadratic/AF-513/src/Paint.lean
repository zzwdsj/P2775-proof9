import Deque
namespace Round2
open Audit Audit.Stack

-- L90-106, row-major schedule of the same ordered event stream. Consume
-- all starts at this row before expiry and querying the queue front.
def feed (p : Priority) (i : Nat) : List Event → List Event → List Event × List Event
  | [], q => ([],q)
  | e::es, q =>
    if e.l ≤ i then feed p i es (enqueue p e q)
    else (e::es,q)

def paint (p : Priority) : Nat → Nat → List Event → List Event → List (Option Nat)
  | 0, _, _, _ => []
  | n+1, i, todo, q =>
    let next := feed p i todo q
    let keep := expire i next.2
    keep.head?.map Event.j :: paint p n (i+1) next.1 keep

theorem feed_ok {p : Priority} {i : Nat} {all todo q : List Event}
    (v : Inv p all todo q i) :
    Inv p all (feed p i todo q).1 (feed p i todo q).2 i ∧
      ∀ e ∈ (feed p i todo q).1, i < e.l := by
  induction todo generalizing q with
  | nil => exact ⟨v,by simp [feed]⟩
  | cons e es ih =>
    rw [feed]
    split
    next le => exact ih (enqueue_ok v le)
    next gt =>
      refine ⟨v,?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl|mem
      · omega
      · have := ((List.pairwise_cons.mp v.future).1 x mem).2.1
        omega

theorem paint_ok {p : Priority} {i : Nat} {all todo q : List Event}
    (n : Nat) (v : Inv p all todo q i) :
    (paint p n i todo q).length = n ∧
    ∀ r, r < n → ∃ ans, (paint p n i todo q)[r]? = some ans ∧ Choice p (Active all (i+r)) ans := by
  induction n generalizing i todo q with
  | zero => simp [paint]
  | succ n ih =>
    obtain ⟨f,late⟩ := feed_ok v
    obtain ⟨a,b⟩ := front_ok f late
    obtain ⟨len,c⟩ := ih b
    rw [paint]
    refine ⟨by simp [len],?_⟩
    intro r hr
    cases r with
    | zero => exact ⟨_,rfl,a⟩
    | succ r =>
      rw [show i+r.succ=i+1+r by omega]
      simpa only [List.getElem?_cons_succ] using c r (by omega)

def bucket (t : Tables) (m : Nat) (h : Int) : Cols :=
  (List.range m).filter (fun j => decide (t.h j = h))

def stream (t : Tables) (n m : Nat) (d h : Int) :=
  edges t.D n d 0 0 (bucket t m h)

def groupRows (p : Priority) (o : Stream) (n : Nat) : List (Option Nat) :=
  paint p n 0 o.es []

def InGroup (t : Tables) (m : Nat) (d h : Int) (i j : Nat) :=
  j < m ∧ t.h j = h ∧ t.D i j ≤ d

theorem asc_filter {xs : Cols} (a : asc xs) (p : Nat → Bool) : asc (xs.filter p) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [List.filter_cons]
    split
    · exact ⟨fun _ m => a.1 _ (List.mem_filter.mp m).1, ih a.2⟩
    · exact ih a.2

theorem event_order {A : Matrix} {n m : Nat} {t : Tables} (s : TableSpec A n m t)
    {d h : Int} (hd : h ≤ d) (es : List Event)
    (order : asc (es.map Event.j)) (bands : ∀ e ∈ es, Band t.D n d e)
    (group : ∀ e ∈ es, e.j < m ∧ t.h e.j = h) : es.Pairwise Before := by
  induction es with
  | nil => simp
  | cons x xs ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih order.2
      (fun e m => bands e (List.mem_cons_of_mem _ m))
      (fun e m => group e (List.mem_cons_of_mem _ m))⟩
    intro y ym
    have b := List.mem_cons_of_mem x ym
    have j : x.j < y.j := order.1 _ (List.mem_map.mpr ⟨y,ym,rfl⟩)
    have hx := group x (by simp)
    have hy := group y b
    exact ⟨j,bands_order s (bands x (by simp)) (bands y b) (Nat.le_of_lt j)
      hy.1 (by omega) (by omega)⟩

theorem bucket_mem {t : Tables} {m j : Nat} {h : Int} :
    j ∈ bucket t m h ↔ j < m ∧ t.h j = h := by simp [bucket]

theorem group_ok {A : Matrix} {n m : Nat} {t : Tables} (s : TableSpec A n m t)
    {d h : Int} (hd : h ≤ d) (p : Priority) :
    let o := stream t n m d h
    o.left ≤ n+(bucket t m h).length ∧ o.right ≤ n+(bucket t m h).length ∧
    (groupRows p o n).length = n ∧
    ∀ i, i < n → ∃ ans, (groupRows p o n)[i]? = some ans ∧ Choice p (InGroup t m d h i) ans := by
  let o := stream t n m d h
  have so : asc (bucket t m h) := asc_filter (range_sorted m) _
  have b : EdgesOK t.D n d 0 0 (bucket t m h) o :=
    edges_ok s h hd _ so (fun j hm => bucket_mem.mp hm) 0 0 (by omega) (by omega)
      (fun _ _ _ => by omega)
  have g : ∀ e ∈ o.es, e.j < m ∧ t.h e.j = h := by
    intro e he
    apply bucket_mem.mp
    rw [← b.ids]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  have ord := event_order s hd o.es (by rw [b.ids]; exact so) b.valid g
  have inv : Inv p o.es o.es [] 0 :=
    ⟨by simp,ord,fun _ h => h,by simp,fun _ _ _ he _ => Or.inl he⟩
  obtain ⟨len,rows⟩ := paint_ok n inv
  refine ⟨b.left,b.right,len,?_⟩
  intro i hi
  obtain ⟨ans,eq,c⟩ := rows i hi
  refine ⟨ans,eq,?_⟩
  rw [Nat.zero_add] at c
  have same : Active o.es i = InGroup t m d h i := by
    funext j
    apply propext
    constructor
    · rintro ⟨e,m,rfl,live⟩
      exact ⟨(g e m).1,(g e m).2,((b.valid e m).valid i hi).mpr live⟩
    · rintro ⟨jm,bh,ok⟩
      have mem := (bucket_mem (t := t) (m := m)).mpr ⟨jm,bh⟩
      rw [← b.ids] at mem
      obtain ⟨e,em,rfl⟩ := List.mem_map.mp mem
      exact ⟨e,em,rfl,((b.valid e em).valid i hi).mp ok⟩
  rw [same] at c
  exact c

#print axioms feed_ok
#print axioms paint_ok
#print axioms asc_filter
#print axioms event_order
#print axioms bucket_mem
#print axioms group_ok
end Round2
