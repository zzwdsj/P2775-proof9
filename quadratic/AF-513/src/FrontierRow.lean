import Prefix
namespace Rows
open Bridge Round2 Audit.Projection

variable {r : Row}

theorem frontier (h : Good r) (z : Int) (lo : 0 ≤ z)
    (hi : z ≤ ((req r).g+(req r).w : Nat)) :
    Frontier (req r) z ((req r).cnt z) := by
  let t := build r.past r.next r.origin
  let q := (req r).cnt z
  change z ≤ (r.past.length+r.next.length : Nat) at hi
  obtain ⟨p,eq,c,sum⟩ := (finished h.old.sorted h.new.sorted r.origin).2.2.2.2 z.toNat (by omega)
  change p+q = z.toNat at eq
  change Cut r.past r.next p q at c
  have a := c.old
  have b := c.new
  have e : z-q=(p:Int) := by omega
  have g := (represents h).1
  have w := (represents h).2
  change Frontier (req r) z q
  refine ⟨b,by omega,?_,?_,?_,?_⟩
  · change z-q ≤ r.past.length
    omega
  · rw [e,g p a,w q b]
    exact sum
  · intro pos lt
    change z-q < r.past.length at lt
    have k := c.left pos (by omega)
    rw [increment g (by omega : 0 ≤ z-q) lt]
    have u := increment w (i := (↑(q-1):Int)) (by omega) (by omega)
    rw [show (↑(q-1):Int)+1=↑q by omega,show (↑(q-1):Int).toNat=q-1 by omega] at u
    rw [u,show (z-q).toNat=p by omega]
    omega
  · intro lt pos
    change q < r.next.length at lt
    have k := c.right lt (by omega)
    have u := increment g (i := z-q-1) (by omega) (by omega)
    rw [Int.sub_add_cancel,show (z-q-1).toNat=p-1 by omega] at u
    rw [u,show (↑(q+1):Int)=↑q+1 by omega,increment w (by omega : 0 ≤ (q:Int))
      (by omega),show (↑q:Int).toNat=q by omega]
    omega

theorem earliest (h : Good r) (x : State) :
    let a := req r
    Earliest (cost (price a.G a.g) (price a.W a.w) (s a x)) a.w (rank a x) ∧
    price a.U (a.g+a.w) (s a x) =
      cost (price a.G a.g) (price a.W a.w) (s a x) (rank a x) := by
  have g := kernel (represents h).1 h.old
  have w := kernel (represents h).2 h.new
  exact merge_rank g.1 w.1 w.2 (frontier h) x

theorem data_ok (h : Good r) (x : State) (cw : Word x.c) : Data (req r) x := by
  have g := kernel (represents h).1 h.old
  have w := kernel (represents h).2 h.new
  exact ⟨h.pos,(quota h).1,(quota h).2,g.1,w.1,cw,g.2,w.2,fun _ => earliest h x⟩

-- An exact row uses quota 0. The projected row uses s = t-H-32.
def limit (r : Row) := v (req r)
def offset (r : Row) := r.H + r.u - (limit r : Int)
def amountG (r : Row) (t : Int) (q : Nat) := t-offset r-q
def score (r : Row) (t : Int) (q : Nat) :=
  price (req r).G r.past.length (amountG r t q) + (req r).W q - (req r).W (limit r)
def total (r : Row) (t : Int) := value (req r) ⟨0,0,t,0⟩

theorem score_eq (r : Row) (t : Int) (j : Nat) (le : j ≤ limit r) :
    trial (req r) ⟨0,0,t,0⟩ j = score r t (limit r-j) := by
  have e : amount (req r) ⟨0,0,t,0⟩ j = amountG r t (limit r-j) := by
    change t-r.H-(r.u-j) = t-(r.H+r.u-(limit r:Int))-(↑(limit r-j):Int)
    omega
  unfold trial score
  rw [e,Int.zero_add]
  rfl

theorem minimize (h : Good r) (t : Int) :
    (∃ q, q ≤ limit r ∧ total r t = score r t q) ∧
    ∀ q, q ≤ limit r → total r t ≤ score r t q := by
  let x : State := ⟨0,0,t,0⟩
  have p := projected (data_ok h x (by change Word 0;unfold Word;omega))
  have le : back (req r) x ≤ limit r := shift_bound _ _
  constructor
  · exact ⟨_,Nat.sub_le _ _,p.1.trans (score_eq r t _ le)⟩
  · intro q hq
    have e := (p.2 (limit r-q) (Nat.sub_le _ _)).1
    unfold x at e
    rw [score_eq r t _ (Nat.sub_le _ _),show limit r-(limit r-q)=q by omega] at e
    exact e

theorem total_eq (r : Row) (x : State) : value (req r) x = x.c + total r x.b := by
  unfold total value
  rw [Int.zero_add]
  rfl

#print axioms frontier
#print axioms earliest
#print axioms data_ok
#print axioms score_eq
#print axioms minimize
#print axioms total_eq
end Rows
