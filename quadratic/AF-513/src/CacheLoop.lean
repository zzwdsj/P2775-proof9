import LocalCache
import CallLists
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Trace

variable {n B : Nat} {cs rs : List Layer} {C : Cache}

theorem break_filter {l : List Nat} {p : Nat → Bool} (ord : l.Pairwise (· ≤ ·))
    (back : ∀ i∈l, ∀ j∈l, i≤j → p j=true → p i=true) :
    l.takeWhile p=l.filter p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    cases e : p x with
    | true =>
      simp [e,ih tail (fun i a j b => back i (.tail _ a) j (.tail _ b))]
    | false =>
      have no : l.filter p=[] := List.filter_eq_nil_iff.mpr fun y m a =>
        Bool.false_ne_true (e.symm.trans (back x (.head _) y (.tail _ m) (first y m) a))
      simp [e,no]
#print axioms break_filter

def requests (cs : List Layer) (L : Calls) :=
  L.flatMap fun x =>
    (if x.1.need && cs.any Layer.realHole then [false,true] else [false]).map (Prod.mk x)

def cachedFee (cs : List Layer) (x : Request) (w y : Nat) :=
  let t := x.1.1
  let z := min t.a (cs.length-1)
  x.2.toNat*firstFee cs+t.l*(cs.length-1)+z*t.a-z*(z+1)/2+w+y*(y-1)/2

def emitY (B : Nat) (cs rs : List Layer) (x : Request) (w : Nat) : Calls :=
  let u := (sweep x.2 x.1.1 cs).1
  ((yValues u cs.length rs).takeWhile fun y =>
    testLimit B (x.1.2+cachedFee cs x w y+lower rs (lockMore u y))).map fun y =>
      (lockMore u y,x.1.2+cachedFee cs x w y+cut (lockMore u y))

theorem emitY_eq (plain : ∀ r∈cs, Plain r) (ne : cs≠[]) (x : Request)
    (mode : Mode x.2 x.1.1 cs) :
    let u := (sweep x.2 x.1.1 cs).1
    emitY B cs rs x (recompute cs x)=
      ((yValues u cs.length rs).filter fun y =>
        testLimit B (x.1.2+preSave x.2 x.1.1 cs y+lower rs (lockMore u y))).map fun y =>
          (lockMore u y,x.1.2+preSave x.2 x.1.1 cs y+cut (lockMore u y)) := by
  intro u
  have fee : cachedFee cs x (recompute cs x)=preSave x.2 x.1.1 cs := by
    funext y
    have e : don x.2 x.1.1 cs=x.2.toNat := by
      cases h : x.2 with
      | false => simp [don]
      | true => simp [don,(mode h).1,(mode h).2]
    rw [preSave_cpp _ _ plain ne,e]
    rfl
  unfold emitY
  rw [fee]
  dsimp only [u]
  apply congrArg (List.map _)
  apply break_filter
  · unfold yValues
    dsimp only
    split
    · exact List.pairwise_lt_range.imp Nat.le_of_lt
    exact .nil
  intro i _ j _ le h
  simp only [testLimit,decide_eq_true_eq] at h ⊢
  exact price_break B x.1.2 x.2 x.1.1 cs rs le h
#print axioms emitY_eq

def cacheLoop (on : Bool) (n B : Nat) (cs rs : List Layer) : Cache → List Request → Calls
  | _,[] => []
  | a,x::xs =>
    let next := fetch on n cs a x
    emitY B cs rs x next.1 ++ cacheLoop on n B cs rs next.2 xs

theorem cache_loop (on : Bool) (inv : CacheOK n cs C) (xs : List Request)
    (ok : ∀ x∈xs, QueryOK n cs x) :
    cacheLoop on n B cs rs C xs=xs.flatMap fun x => emitY B cs rs x (recompute cs x) := by
  induction xs generalizing C with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨e,a,_⟩ := fetch_spec on inv (ok _ (.head _))
    rw [cacheLoop,List.flatMap_cons,e,ih a (fun _ m => ok _ (.tail _ m))]
#print axioms cache_loop
end Scan
end P2775Temporal
