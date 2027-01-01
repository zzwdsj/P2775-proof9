import Prepare
namespace Round2
open Audit Audit.Stack

structure Event where
  j : Nat
  l : Nat
  r : Nat   -- exclusive, equal to AF.cpp right[j]+1
  deriving Repr, DecidableEq

structure Band (D : Matrix) (n : Nat) (d : Int) (e : Event) : Prop where
  ne : e.l < e.r
  cap : e.r ≤ n
  valid : ∀ i, i < n → (D i e.j ≤ d ↔ e.l ≤ i ∧ i < e.r)

theorem extrema (P : Nat → Prop) (n : Nat) (ex : ∃ i, i < n ∧ P i) :
    ∃ l u, l ≤ u ∧ u < n ∧ P l ∧ P u ∧ ∀ i, i < n → P i → l ≤ i ∧ i ≤ u := by
  induction n with
  | zero => obtain ⟨_,b,_⟩ := ex; omega
  | succ n ih =>
    by_cases prev : ∃ i, i < n ∧ P i
    · obtain ⟨l,u,lu,un,pl,pu,h⟩ := ih prev
      by_cases last : P n
      · refine ⟨l,n,by omega,by omega,pl,last,?_⟩
        intro i le p
        by_cases z : i = n
        · omega
        · have := h i (by omega) p
          omega
      · refine ⟨l,u,lu,by omega,pl,pu,?_⟩
        intro i le p
        have : i ≠ n := by intro z; subst i; contradiction
        exact h i (by omega) p
    · have only : ∀ i, i < n+1 → P i → i = n := by
        intro i hi pi
        by_cases lt : i < n
        · exact False.elim (prev ⟨i,lt,pi⟩)
        · omega
      obtain ⟨x,hx,p⟩ := ex
      have eq := only _ hx p
      subst x
      exact ⟨n,n,by omega,by omega,p,p,fun i hi pi => by have := only i hi pi; omega⟩

variable {A : Matrix} {n m : Nat} {t : Tables} {d : Int}

theorem band_exists (s : TableSpec A n m t) {j : Nat} (hj : j < m) (hd : t.h j ≤ d) :
    ∃ l r, Band t.D n d ⟨j,l,r⟩ := by
  obtain ⟨a,ha,eq⟩ := (s.col j hj).1
  obtain ⟨l,u,le,un,pl,pu,h⟩ := extrema (fun i => t.D i j ≤ d) n ⟨a,ha,by omega⟩
  refine ⟨l,u+1,⟨Nat.lt_succ_of_le le,un,?_⟩⟩
  intro i hi
  dsimp only
  constructor
  · intro p
    have := h i hi p
    omega
  · rintro ⟨li,iu⟩
    obtain ⟨k,hk,z⟩ := (s.row i hi).1
    rcases Nat.le_total k j with kj|jk
    · have := s.monge l i k j li kj
      have := (s.row l (by omega)).2 k hk
      omega
    · have := s.monge i u j k (by omega) jk
      have := (s.row u un).2 k hk
      omega

theorem bands_order (s : TableSpec A n m t) {a b : Event}
    (x : Band t.D n d a) (y : Band t.D n d b)
    (ab : a.j ≤ b.j) (cap : b.j < m) (same : t.h a.j = t.h b.j) (hd : t.h b.j ≤ d) :
    a.l ≤ b.l ∧ a.r ≤ b.r := by
  obtain ⟨i,hi,ei⟩ := (s.col a.j (by omega)).1
  obtain ⟨k,hk,ek⟩ := (s.col b.j cap).1
  have ai := (x.valid i hi).mp (by omega)
  have bk := (y.valid k hk).mp (by omega)
  have al := x.ne
  have ar := x.cap
  have bl := y.ne
  have br := y.cap
  constructor
  · by_cases le : a.l ≤ b.l
    · exact le
    · have p := s.monge b.l i a.j b.j (by omega) ab
      have v := (s.col b.j cap).2 i hi
      have z := (y.valid b.l (by omega)).mpr (by omega)
      exact ((x.valid b.l (by omega)).mp (by omega)).1
  · by_cases le : a.r ≤ b.r
    · exact le
    · have p := s.monge k (a.r-1) a.j b.j (by omega) ab
      have v := (s.col a.j (by omega)).2 k hk
      have z := (x.valid (a.r-1) (by omega)).mpr (by omega)
      have := (y.valid (a.r-1) (by omega)).mp (by omega)
      omega

-- A pointer stops at the first false comparison. Charge that comparison too.
def seek (p : Nat → Bool) : Nat → Nat → Nat × Nat
  | 0, i => (i,0)
  | fuel+1, i =>
    if p i then
      let o := seek p fuel (i+1)
      (o.1,o.2+1)
    else (i,1)

theorem seek_ok (p : Nat → Bool) (fuel i z : Nat) (le : i ≤ z) (cap : z ≤ i+fuel)
    (yes : ∀ x, i ≤ x → x < z → p x = true) (no : z < i+fuel → p z = false) :
    (seek p fuel i).1 = z ∧ (seek p fuel i).2 + i ≤ z+1 := by
  induction fuel generalizing i with
  | zero => simp [seek]; omega
  | succ f ih =>
    by_cases lt : i < z
    · have h := ih (i+1) (by omega) (by omega)
        (fun x a b => yes x (by omega) b) (fun a => no (by omega))
      simp only [seek,yes i (by omega) lt, if_true]
      omega
    · have e : i = z := by omega
      subst i
      simp [seek,no (by omega)]; omega

structure Stream where
  es : List Event
  left : Nat
  right : Nat
  deriving Repr

-- AF.cpp 96-102. r is exclusive, initially zero. At the first viable
-- position, skip the already known feasible cell and start testing r+1.
def edges (D : Matrix) (n : Nat) (d : Int) : Nat → Nat → Cols → Stream
  | _, _, [] => ⟨[],0,0⟩
  | l, r, j::js =>
    let a := seek (fun i => decide (D i j > d)) (n-l) l
    let start := max r (a.1+1)
    let b := seek (fun i => decide (D i j ≤ d)) (n-start) start
    let tail := edges D n d a.1 b.1 js
    ⟨⟨j,a.1,b.1⟩::tail.es, a.2+tail.left, b.2+tail.right⟩

structure EdgesOK (D : Matrix) (n : Nat) (d : Int) (l r : Nat) (js : Cols) (o : Stream) : Prop where
  ids : o.es.map Event.j = js
  valid : ∀ e ∈ o.es, Band D n d e
  left : o.left+l ≤ n+js.length
  right : o.right+r ≤ n+js.length

theorem edges_ok (s : TableSpec A n m t) (h : Int) (hd : h ≤ d)
    (js : Cols) (so : asc js) (group : ∀ j ∈ js, j < m ∧ t.h j = h)
    (l r : Nat) (ln : l ≤ n) (rn : r ≤ n)
    (lower : ∀ e : Event, e.j ∈ js → Band t.D n d e → l ≤ e.l ∧ r ≤ e.r) :
    EdgesOK t.D n d l r js (edges t.D n d l r js) := by
  induction js generalizing l r with
  | nil => exact ⟨rfl,by simp [edges],by simpa [edges] using ln,by simpa [edges] using rn⟩
  | cons j js ih =>
    obtain ⟨jm,eq⟩ := group j (by simp)
    obtain ⟨x,y,e⟩ := band_exists s jm (by omega : t.h j ≤ d)
    obtain ⟨lx,ry⟩ := lower _ (by simp) e
    have xy : x < y := e.ne
    have yn : y ≤ n := e.cap
    change l ≤ x at lx
    change r ≤ y at ry
    let p := fun i => decide (t.D i j > d)
    let q := fun i => decide (t.D i j ≤ d)
    have first := seek_ok p (n-l) l x lx (by omega)
      (by
        intro i _ hi
        have u := e.valid i (by omega)
        dsimp only at u
        exact decide_eq_true (by omega))
      (by
        intro _
        have u : t.D x j ≤ d := (e.valid x (by omega)).mpr ⟨Nat.le_refl x,xy⟩
        exact decide_eq_false (by omega))
    let start := max r (x+1)
    have st : start ≤ y := by unfold start; omega
    have second := seek_ok q (n-start) start y st (by omega)
      (by
        intro i lo hi
        have a : x ≤ i := by unfold start at lo; omega
        exact decide_eq_true ((e.valid i (by omega)).mpr ⟨a,hi⟩))
      (by
        intro lt
        have u := e.valid y (by omega)
        dsimp only at u
        exact decide_eq_false (by omega))
    have tail := ih so.2 (fun k hk => group k (List.mem_cons_of_mem _ hk)) x y
      (by omega) yn (by
        intro b hb eb
        obtain ⟨bm,bh⟩ := group b.j (List.mem_cons_of_mem _ hb)
        exact bands_order s e eb (Nat.le_of_lt (so.1 _ hb)) bm (eq.trans bh.symm) (by omega))
    rw [edges]
    unfold p at first
    rw [first.1]
    unfold q start at second
    rw [second.1]
    refine ⟨by simp [tail.ids],?_,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact e
      · exact tail.valid z hz
    · have := tail.left
      dsimp only [List.length_cons]
      omega
    · have := tail.right
      dsimp only [List.length_cons]
      omega

#print axioms extrema
#print axioms band_exists
#print axioms bands_order
#print axioms seek_ok
#print axioms edges_ok
end Round2
