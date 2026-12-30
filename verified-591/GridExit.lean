import DriverCost
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Trace

theorem cut_before {α : Type} {l : List Nat} (p : Nat → Bool) (f : Nat → List α)
    (q : α → Bool) (ord : l.Pairwise (· ≤ ·))
    (ok : ∀ i∈l, ∀ j∈l, i≤j → ∀ v∈f j, q v=true → p i=true) :
    ((l.takeWhile p).flatMap f).filter q=(l.flatMap f).filter q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    cases e : p x with
    | true =>
      simp only [List.takeWhile_cons,e,if_true,List.flatMap_cons,List.filter_append]
      rw [ih tail (fun i mi j mj => ok i (.tail _ mi) j (.tail _ mj))]
    | false =>
      have none : ((x::xs).flatMap f).filter q=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro v m a
        obtain ⟨j,mj,b⟩ := List.mem_flatMap.mp m
        have le : x≤j := by
          rcases List.mem_cons.mp mj with rfl|t
          · exact Nat.le_refl _
          exact first j t
        exact Bool.false_ne_true (e.symm.trans (ok _ (.head _) j mj le v b a))
      rw [none]
      simp [e]
#print axioms cut_before

theorem prefix_le {i j : Nat} {l : List Nat} (le : i≤j) (m : j∈List.range (cppPrefix l).length) :
    (cppPrefix l)[i]?.getD 0≤(cppPrefix l)[j]?.getD 0 := by
  have a := List.mem_range.mp m
  unfold cppPrefix at *
  obtain ⟨len,get⟩ := running_spec (ordered l) 0
  rw [get i (by omega),get j (by omega)]
  simpa [weight] using shorter_take id (ordered l) le
#print axioms prefix_le

structure Grid where
  ready : List Nat
  locked : List Nat
  price : Nat
  c : Nat
  need : Bool

def Grid.val (d : Grid) (a l : Nat) :=
  d.price+(cppPrefix d.ready)[a]?.getD 0+(cppPrefix d.locked)[l]?.getD 0
def Grid.item (d : Grid) (a l : Nat) : EntryState × Nat :=
  (⟨a,l,-(d.c:Int),d.need⟩,d.val a l+a+l+d.c)
def Grid.outer (d : Grid) (M B a : Nat) :=
  decide (a<M ∧ d.price+(cppPrefix d.ready)[a]?.getD 0+a+d.c≤B)
def Grid.inner (d : Grid) (M B : Nat) (rs : List Layer) (a l : Nat) :=
  decide (a+l<M ∧ (d.item a l).2≤B) &&
    testLimit B (d.val a l+lower rs (d.item a l).1)
def Grid.as (d : Grid) := List.range (cppPrefix d.ready).length
def Grid.ls (d : Grid) := List.range (cppPrefix d.locked).length
def Grid.loop (d : Grid) (M B : Nat) (rs : List Layer) : Calls :=
  if d.price+d.c>B then [] else
    (((d.as.takeWhile (d.outer M B)).flatMap fun a =>
      (d.ls.takeWhile (d.inner M B rs a)).map (d.item a))).filter (checkOffer M B rs false)

theorem Grid.inner_ok (d : Grid) {M B a i j : Nat} {rs : List Layer}
    (le : i≤j) (m : j∈d.ls) (ok : checkOffer M B rs false (d.item a j)=true) :
    d.inner M B rs a i=true := by
  have p := prefix_le le m
  have z := lb_mono targets rs (show a+i+(-(d.c:Int)).toNat≤a+j+(-(d.c:Int)).toNat by omega)
  simp only [inner,item,val,checkOffer,lower,left,right,cut,testLimit,Bool.and_eq_true,
    Bool.false_or,decide_eq_true_eq] at ok ⊢
  exact ⟨⟨by omega,by omega⟩,by omega⟩
#print axioms Grid.inner_ok
end Scan
end P2775Temporal
