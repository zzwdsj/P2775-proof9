import MainFinalProgram
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys

variable {n M B : Nat} {a : ForwardTables} {rs : List Layer}

def offerAt (M H B : Nat) (x : EntryState × Nat) :=
  decide (x.1.a+x.1.l<M ∧ max (left x.1) x.1.need.toNat≤H ∧ x.2≤B)

def Grid.atInner (d : Grid) (a : ForwardTables) (M B k l : Nat) :=
  if k+l<M ∧ (d.item k l).2≤B then
    atGuard a 0 B ((d.item k l).1,d.val k l)
  else false

def Grid.atLoop (d : Grid) (a : ForwardTables) (M B : Nat) : Calls :=
  if d.price+d.c>B then [] else
    (((d.as.takeWhile (d.outer M B)).flatMap fun k =>
      (d.ls.takeWhile (d.atInner a M B k)).map (d.item k))).filter (offerAt M (a.count holes 1) B)

theorem Grid.at_inner (d : Grid) (u : Located a n 1 rs) (w : M≤n)
    (c : d.c≤n) (bud : B≤infCost) (k l : Nat) :
    d.atInner a M B k l=d.inner M B rs k l := by
  unfold Grid.atInner Grid.inner
  split
  · rename_i g
    have col : CppColumns n (d.item k l).1 := by
      simp only [CppColumns,Grid.item,right,left]
      omega
    rw [u.guard B ((d.item k l).1,d.val k l) col,cpp_guard bud]
    simp [g.1,g.2]
  · rename_i g
    simp [g]
#print axioms Grid.at_inner

theorem tested_prefix {α : Type} (p : α → Bool) (l : List α) :
    ∀ x∈l.takeWhile p, p x=true := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases e : p x with
    | false => simp [e]
    | true =>
      rw [List.takeWhile_cons_of_pos e]
      exact fun y h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ e) (ih y)
#print axioms tested_prefix

theorem Grid.at_loop (d : Grid) (u : Located a n 1 rs) (w : M≤n)
    (c : d.c≤n) (bud : B≤infCost) : d.atLoop a M B=d.loop M B rs := by
  have e : d.atInner a M B=d.inner M B rs := funext fun k => funext (d.at_inner u w c bud k)
  rw [Grid.atLoop,Grid.loop,e,u.counts]
  split
  · rfl
  apply List.filter_congr
  intro x m
  obtain ⟨k,_,ml⟩ := List.mem_flatMap.mp m
  obtain ⟨l,h,rfl⟩ := List.mem_map.mp ml
  have pass := tested_prefix _ _ l h
  simp only [Grid.inner,Bool.and_eq_true] at pass
  have price := pass.2
  have ok : testLimit B ((d.item k l).2+lower rs (d.item k l).1-cut (d.item k l).1)=true := by
    change testLimit B (d.val k l+lower rs (d.item k l).1)=true at price
    simp only [testLimit,decide_eq_true_eq,Grid.item,cut] at price ⊢
    omega
  simp only [checkOffer,offerAt,ok,Bool.or_true,Bool.and_true]
#print axioms Grid.at_loop

variable {T : RootedTree} {W : World}
local instance (p q d : Nat) (r z : Pay) : Decidable (cppAllowed p q d r z) := by
  unfold cppAllowed; infer_instance
local instance (v : Bins) (k : P2775Temporal.Counts) : Decidable (v.fits k) := by
  unfold Bins.fits; infer_instance

def Adj.atPayments (G : Adj T) (s : Nat) (A : Holes) (a : ForwardTables) (M B : Nat)
    (f : ForkInput) : Calls :=
  let d := f.h-1
  let b := G.vectors A (ascent T f.y 1) f.y
  let adj := b.adjust f.m f.g
  let v := Bins.mk adj.2.1 (G.otherDepths A s f.y d) adj.2.2
  payments.flatMap fun r => payments.flatMap fun z =>
    if cppAllowed b.sizeG (G.otherSize A s f.y d) d r z ∧ v.fits (payCounts r z) then
      (paymentGrid v d f.base r z f.need).atLoop a M B
    else []

theorem Job.at_payments (j : Job T W)
    (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) (bud : B≤infCost)
    (f : ForkInput) :
    j.adj.atPayments W.robot W.holes a (initWidth T W.robot W.holes) B f=
      j.adj.paymentsFor W.robot W.holes B f := by
  have two : 2≤T.vertices.length := distinct_length (l:=[W.robot,T.root])
    (by simp [j.ns]) (by simp [show W.robot∈T.vertices from j.vs,T.root_mem])
  have w : initWidth T W.robot W.holes≤T.vertices.length := by
    have := (capacity_totals j.vs j.va).1
    unfold initWidth; omega
  have cap (v : Bins) (d b : Nat) (r z : Pay) (need : Bool) :
      (paymentGrid v d b r z need).c≤T.vertices.length := by
    simp only [paymentGrid,payFront,Pay.hit]
    repeat' first | omega | split
  simp only [Adj.atPayments,Adj.paymentsFor,Grid.at_loop _ u w (cap _ _ _ _ _ _) bud]
#print axioms Job.at_payments
end Scan
end P2775Temporal
