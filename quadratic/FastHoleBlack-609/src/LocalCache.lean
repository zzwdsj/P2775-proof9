import ArrayIndex
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Trace

abbrev Cache := Nat → Option Nat
abbrev Request := (EntryState × Nat) × Bool
def cold : Cache := fun _ => none
def slot (n : Nat) (cs : List Layer) (x : Request) :=
  cacheId n cs.length x.1.1 x.2.toNat
def recompute (cs : List Layer) (x : Request) := bWalk x.2 x.1.1 cs
def QueryOK (n : Nat) (cs : List Layer) (x : Request) :=
  (-(n:Int)≤x.1.1.b ∧ x.1.1.b≤(n:Int)) ∧ Mode x.2 x.1.1 cs
def CacheOK (n : Nat) (cs : List Layer) (C : Cache) :=
  ∀ x, QueryOK n cs x → ∀ w, C (slot n cs x)=some w → w=recompute cs x

def fetch (on : Bool) (n : Nat) (cs : List Layer) (C : Cache) (x : Request) : Nat × Cache :=
  if on then
    let i := slot n cs x
    match C i with
    | some w => (w,C)
    | none => let w := recompute cs x
              (w,fun j => if j=i then some w else C j)
  else (recompute cs x,C)

variable {n : Nat} {cs : List Layer} {C : Cache} {x : Request}

theorem cold_ok : CacheOK n cs cold := by
  intro x _ w h
  contradiction
#print axioms cold_ok

theorem query_bound (ok : QueryOK n cs x) :
    slot n cs x<3*(cs.length+1)*(2*n+1) := by
  apply cache_safe ok.1.1 ok.1.2
  cases e : x.2 with
  | false => exact Nat.zero_le _
  | true => rw [(ok.2 e).1]; decide
#print axioms query_bound

theorem fetch_spec (on : Bool) (inv : CacheOK n cs C) (ok : QueryOK n cs x) :
    (fetch on n cs C x).1=recompute cs x ∧ CacheOK n cs (fetch on n cs C x).2 ∧
    (on=true → (fetch on n cs C x).2 (slot n cs x)=some (recompute cs x)) := by
  cases on with
  | false => exact ⟨rfl,inv,by simp⟩
  | true =>
    cases h : C (slot n cs x) with
    | some w =>
      have e := inv x ok w h
      simp only [fetch,if_true,h]
      exact ⟨e,inv,fun _ => congrArg some e⟩
    | none =>
      simp only [fetch,if_true,h]
      refine ⟨trivial,?_,fun _ => trivial⟩
      intro y hy w m
      dsimp only at m
      split at m
      · rename_i same
        cases m
        exact cache_hit ok.1 hy.1 (Eq.symm same) ok.2 hy.2
      exact inv y hy w m
#print axioms fetch_spec
end Scan
end P2775Temporal
