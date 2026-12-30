import DirectCalls
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

open Pay
def payments : List Pay := [G,S,F,Y,NONE]

theorem payments_all (r : Pay) : r∈payments := by cases r <;> simp [payments]
#print axioms payments_all

structure ForkInput where
  need : Bool
  y : Nat
  h : Nat
  m : Nat
  g : Nat
  base : Nat

local instance (T : RootedTree) (y h : Nat) (r z : Pay) : Decidable (allowed T y h r z) := by
  unfold allowed; infer_instance
local instance (v : Bins) (k : P2775Temporal.Counts) : Decidable (v.fits k) := by
  unfold Bins.fits; infer_instance

def payCalls (T : RootedTree) (s : Nat) (A : Holes) (f : ForkInput) : Calls :=
  let v := forkDepths T A f.y s f.h f.m f.g
  payments.flatMap fun r => payments.flatMap fun z =>
    if _ : allowed T f.y f.h r z ∧ v.fits (payCounts r z) then
      (List.range ((priceRow v f.h r z true).length+1)).flatMap fun a =>
      (List.range ((priceRow v f.h r z false).length+1)).map fun l =>
        (⟨a,l,-(payFront r z:Int),f.need⟩,entryPrice v f.h f.base r z a l)
    else []

theorem pay_calls (T : RootedTree) (s : Nat) (A : Holes) (f : ForkInput)
    (t : EntryState) (c : Nat) :
    pricesOf (payCalls T s A f) t c ↔
    let v := forkDepths T A f.y s f.h f.m f.g
    ∃ r z, allowed T f.y f.h r z ∧ t.b= - (payFront r z:Int) ∧ t.need=f.need ∧
      admissible v f.h r z t.a t.l ∧ c=entryPrice v f.h f.base r z t.a t.l := by
  simp only [pricesOf,payCalls,List.mem_flatMap,payments_all,true_and]
  constructor
  · rintro ⟨r,z,m⟩
    split at m
    · rename_i h
      obtain ⟨a,ha,m⟩ := List.mem_flatMap.mp m
      obtain ⟨l,hl,e⟩ := List.mem_map.mp m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨r,z,h.1,rfl,rfl,⟨h.2,Nat.le_of_lt_succ (List.mem_range.mp ha),
        Nat.le_of_lt_succ (List.mem_range.mp hl)⟩,rfl⟩
    · simp at m
  · rintro ⟨r,z,ok,b,d,⟨fit,ha,hl⟩,rfl⟩
    refine ⟨r,z,?_⟩
    rw [dif_pos ⟨ok,fit⟩]
    exact List.mem_flatMap.mpr ⟨t.a,List.mem_range.mpr (Nat.lt_succ_of_le ha),
      List.mem_map.mpr ⟨t.l,List.mem_range.mpr (Nat.lt_succ_of_le hl),
        Prod.ext (by simp [← b,← d]) rfl⟩⟩
#print axioms pay_calls
end Scan
end P2775Temporal
