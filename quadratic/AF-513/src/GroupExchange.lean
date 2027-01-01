import NearestPrefix
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x : Nat} {A B : Holes} {p : PairList Nat}

variable {f : Nat → Nat} {d : Nat → Nat → Nat} {l r : List Nat} {k t : Nat}

theorem credit_dual (f : Nat → Nat) (t : Nat) (l : List Nat) :
    weight (fun z => min t (f z)) l + weight (credit f t) l = l.length * t := by
  induction l with
  | nil => simp [weight]
  | cons x l ih =>
    simp only [List.length_cons,Nat.succ_mul,weight,List.map_cons,List.sum_cons,credit] at ih ⊢
    omega

theorem nearest_import (f : Nat → Nat) (t : Nat) (nd : l.Nodup) (nr : r.Nodup)
    (sub : r ⊆ l) (k : Nat) (hk : k ≤ r.length) :
    let j := (nearest f l).take k
    weight f j + weight (credit f t) r ≤
      weight f r + weight (credit f t) j + (r.length-k)*t := by
  dsimp only
  have order := nearest_order f l
  have nl := (nearest_perm f l).nodup_iff.mpr nd
  have np := (List.take_sublist k r).nodup nr
  have small : r.take k ⊆ nearest f l := fun _ h =>
    (nearest_perm f l).mem_iff.mpr (sub (List.take_subset k r h))
  have a := prefix_minimal order nl np small
  have b := prefix_minimal (f:=fun z => min t (f z))
    (order.imp (by intro i j h; dsimp only at h ⊢; omega)) nl np small
  have len : (r.take k).length=k := by simp [Nat.min_eq_left hk]
  have size : ((nearest f l).take k).length=k := by
    have := (split_subset np nl small).length_eq
    rw [List.length_append,len] at this
    simp only [List.length_take,Nat.min_eq_left (show k≤(nearest f l).length by omega)]
  rw [len] at a b
  have c := credit_dual f t (r.take k)
  have e := credit_dual f t ((nearest f l).take k)
  rw [len] at c
  rw [size] at e
  have rest := credit_cap f t (r.drop k)
  rw [List.length_drop] at rest
  have split : ∀ g, weight g r = weight g (r.take k) + weight g (r.drop k) := by
    intro g
    rw [← weight_append,List.take_append_drop]
  rw [split (credit f t),split f]
  omega

theorem transport_credit (lip : ∀ i j, f i ≤ d i j + f j) (t : Nat) (p : PairList Nat) :
    weight (credit f t) (dst p) ≤ cost d p + weight (credit f t) (src p) := by
  induction p with
  | nil => simp [weight,src,dst,cost]
  | cons e p ih =>
    obtain ⟨i,j⟩ := e
    have := lip i j
    simp only [src,dst,weight,List.map_cons,List.sum_cons,credit,cost] at ih ⊢
    omega

-- Internal pairs may change both the location and the later use of a hole.
-- Incoming and outgoing lists are allowed to be nonempty at the same time.
structure GroupMove (old new blocked : List Nat) where
  same : List Nat
  internal : PairList Nat
  incoming : List Nat
  outgoing : List Nat
  before : old.Perm (same ++ src internal ++ outgoing)
  after : new.Perm (same ++ dst internal ++ incoming)
  vacant : incoming ⊆ blocked
  distinctOld : old.Nodup
  distinctNew : new.Nodup
  distinctBlocked : blocked.Nodup

variable {old new blocked used : List Nat}

def GroupMove.fee (m : GroupMove old new blocked) (d : Nat → Nat → Nat) (f : Nat → Nat) :=
  cost d m.internal + weight f m.outgoing + weight f m.incoming

theorem GroupMove.count (m : GroupMove old new blocked) :
    old.length + m.incoming.length = new.length + m.outgoing.length := by
  have h := m.before.length_eq
  have g := m.after.length_eq
  simp only [List.length_append,src,dst,List.length_map] at h g
  omega

theorem GroupMove.credit_bound (m : GroupMove old new blocked)
    (lip : ∀ i j, f i ≤ d i j + f j) (t : Nat) :
    weight (credit f t) new + m.outgoing.length*t + weight f m.incoming ≤
      m.fee d f + weight (credit f t) old + weight (credit f t) m.incoming := by
  have a := transport_credit lip t m.internal
  have b := price_floor f t m.outgoing
  have perm : ∀ {xs ys : List Nat}, xs.Perm ys → weight (credit f t) xs = weight (credit f t) ys :=
    fun h => weight_perm h _
  rw [perm m.before,perm m.after,weight_append,weight_append,weight_append,weight_append]
  unfold fee
  omega

#print axioms nearest_import
#print axioms GroupMove.credit_bound

theorem GroupMove.export_bound (m : GroupMove old new blocked)
    (lip : ∀ i j, f i ≤ d i j + f j) (nu : used.Nodup) (sub : used ⊆ new)
    (out : new.length ≤ old.length) :
    let j := old.length-new.length
    let sorted := nearest f old
    weight f (sorted.take j) + weight f ((sorted.drop j).take used.length) ≤
      m.fee d f + weight f used := by
  dsimp only
  have n := (split_subset nu m.distinctNew sub).length_eq
  rw [List.length_append] at n
  have perm := nearest_perm f old
  have len := perm.length_eq
  let j := old.length-new.length
  obtain ⟨t,_,eq⟩ := prefix_tight (nearest_order f old) (k:=j+used.length)
    (by unfold j; omega) (t:=0) (fun _ _ => Nat.zero_le _)
  have e : weight (credit f t) (nearest f old) = weight (credit f t) old := weight_perm perm _
  rw [List.take_add,weight_append,e,Nat.add_mul] at eq
  have size : m.outgoing.length = j + m.incoming.length := by
    have := m.count
    unfold j
    omega
  have h := m.credit_bound lip t
  rw [size,Nat.add_mul] at h
  have c := credit_cap f t m.incoming
  have b := pick_floor f t m.distinctNew nu sub
  change weight f ((nearest f old).take j) + weight f (((nearest f old).drop j).take _) ≤ _
  omega

theorem GroupMove.import_bound (m : GroupMove old new blocked)
    (lip : ∀ i j, f i ≤ d i j + f j) (nu : used.Nodup) (sub : used ⊆ new)
    (inc : old.length ≤ new.length) :
    let j := new.length-old.length
    let added := (nearest f blocked).take j
    weight f added + weight f ((nearest f (old++added)).take used.length) ≤
      m.fee d f + weight f used := by
  let j := new.length-old.length
  let added := (nearest f blocked).take j
  have count := m.count
  have nj : j ≤ m.incoming.length := by unfold j; omega
  have nr : m.incoming.Nodup :=
    (List.pairwise_append.mp (m.after.nodup_iff.mp m.distinctNew)).2.1
  have lim := (split_subset nr m.distinctBlocked m.vacant).length_eq
  rw [List.length_append] at lim
  have len : added.length=j := by
    rw [show added=(nearest f blocked).take j by rfl,List.length_take,(nearest_perm _ _).length_eq]
    omega
  have perm := nearest_perm f (old++added)
  have size := (split_subset nu m.distinctNew sub).length_eq
  rw [List.length_append] at size
  obtain ⟨t,_,eq⟩ := prefix_tight (nearest_order f (old++added)) (k:=used.length)
    (by rw [perm.length_eq,List.length_append,len]; unfold j; omega)
    (t:=0) (fun _ _ => Nat.zero_le _)
  have e : weight (credit f t) (nearest f (old++added)) = weight (credit f t) (old++added) :=
    weight_perm perm _
  rw [e,weight_append] at eq
  have ni := nearest_import f t m.distinctBlocked nr m.vacant j nj
  have rem : m.incoming.length-j=m.outgoing.length := by unfold j; omega
  dsimp only at ni
  rw [rem] at ni
  change weight f added + weight (credit f t) m.incoming ≤
    weight f m.incoming + weight (credit f t) added + m.outgoing.length*t at ni
  have h := m.credit_bound lip t
  have b := pick_floor f t m.distinctNew nu sub
  change weight f added + weight f ((nearest f (old++added)).take used.length) ≤ _
  omega

#print axioms GroupMove.export_bound
#print axioms GroupMove.import_bound

end P2775Temporal
