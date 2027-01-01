import Pointers
namespace Rows
open Bridge Round2

structure Source (a : Vec) (o : Int) : Prop where
  sorted : Sorted a
  size : a.length ≤ 1000
  range : ∀ i, i < a.length → -2000 ≤ item a i-o ∧ item a i-o ≤ 2000

def read {α : Type} (f : Nat → α) (i : Int) := f i.toNat

structure Row where
  past : Vec
  next : Vec
  origin : Int
  i : Nat
  u : Int
  virt : Bool
  d : Int
  H : Int
  F : Int
  holes : Int
  tasks : Int

def req (r : Row) : Req :=
  let t := build r.past r.next r.origin
  ⟨r.i,r.u,r.virt,r.d,r.H,r.F,read t.G,read t.W,read t.U,read t.cnt,
    r.past.length,r.next.length,r.holes,r.tasks⟩

structure Good (r : Row) : Prop where
  old : Source r.past r.origin
  new : Source r.next r.origin
  pos : 0 < r.u
  window : r.virt = true → 33 ≤ r.u ∧ r.u ≤ 32 + (r.next.length : Int)

variable {a b : Vec} {o : Int} {r : Row}

theorem finished (sa : Sorted a) (sb : Sorted b) (o : Int) :
    let t := build a b o
    t.p = a.length ∧ t.q = b.length ∧
    (∀ i, i ≤ a.length → t.G i = pref a o i) ∧
    (∀ i, i ≤ b.length → t.W i = pref b o i) ∧
    (∀ i, i ≤ a.length+b.length → Record a b o t i) := by
  have h := loop_ok sa sb o (a.length+b.length) (by omega)
  have s := h.size
  have x := h.cut.old
  have y := h.cut.new
  unfold build
  exact ⟨by omega,by omega,fun i hi => h.g i (by omega),fun i hi => h.w i (by omega),h.all⟩

theorem prefix_bound (h : Source a o) (i : Nat) (lt : i ≤ a.length) :
    -2000*(i:Int) ≤ pref a o i ∧ pref a o i ≤ 2000*(i:Int) := by
  induction i with
  | zero => simp [pref]
  | succ i ih =>
    have := ih (by omega)
    have := h.range i lt
    rw [pref];omega

def Represents (P : Int → Int) (a : Vec) (o : Int) :=
  ∀ i : Nat, i ≤ a.length → P i = pref a o i

theorem represents (h : Good r) :
    Represents (req r).G r.past r.origin ∧ Represents (req r).W r.next r.origin := by
  obtain ⟨_,_,g,w,_⟩ := finished h.old.sorted h.new.sorted r.origin
  exact ⟨fun i hi => by simpa [req,read] using g i hi,
         fun i hi => by simpa [req,read] using w i hi⟩

variable {P : Int → Int}
theorem increment (e : Represents P a o) {i : Int} (lo : 0 ≤ i) (hi : i < a.length) :
    P (i+1)-P i = item a i.toNat-o := by
  have g := e i.toNat (by omega)
  have w := e (i.toNat+1) (by omega)
  rw [pref,show (↑(i.toNat+1):Int)=i+1 by omega] at w
  rw [Int.toNat_of_nonneg lo] at g
  omega

theorem kernel (e : Represents P a o) (h : Source a o) :
    KernelOn P 0 a.length slope ∧ (∀ t : Int, 0 ≤ t → t ≤ a.length → Word (P t)) := by
  refine ⟨⟨by omega,by decide,?_,?_⟩,?_⟩
  · intro t lo hi
    rw [increment e lo hi]
    have := h.range t.toNat (by omega)
    unfold slope;omega
  · intro i j lo le hi
    rw [increment e lo (by omega),increment e (by omega : 0 ≤ j) hi]
    have := h.sorted i.toNat j.toNat (by omega) (by omega)
    omega
  · intro t lo hi
    have z := e t.toNat (by omega)
    rw [Int.toNat_of_nonneg lo] at z
    have := prefix_bound h t.toNat (by omega)
    have := h.size
    unfold Word
    omega

theorem U_word (h : Good r) {z : Int} (lo : 0 ≤ z)
    (hi : z ≤ (r.past.length+r.next.length : Nat)) : Word ((req r).U z) := by
  obtain ⟨p,_,cut,eq⟩ := (finished h.old.sorted h.new.sorted r.origin).2.2.2.2 z.toNat (by omega)
  have := prefix_bound h.old _ cut.old
  have := prefix_bound h.new _ cut.new
  have := h.old.size
  have := h.new.size
  have := cut.old
  have := cut.new
  change Word ((build r.past r.next r.origin).U z.toNat)
  unfold Word;omega

theorem quota (h : Good r) :
    (r.virt = true → r.u = 32+(v (req r) : Int)) ∧ v (req r) ≤ r.next.length := by
  by_cases z : r.virt = true
  · have := h.window z
    simp only [v,req,z,if_true]
    omega
  · simp [v,req,z]

#print axioms finished
#print axioms prefix_bound
#print axioms represents
#print axioms increment
#print axioms kernel
#print axioms U_word
#print axioms quota
end Rows
