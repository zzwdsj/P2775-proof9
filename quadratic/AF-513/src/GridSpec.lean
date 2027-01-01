import GridExit
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Trace

theorem flat_filter {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).filter p=l.flatMap (fun x => (f x).filter p) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.filter_append,ih,List.flatMap_cons]
#print axioms flat_filter

theorem Grid.outer_ok (d : Grid) {M B i j l : Nat} {rs : List Layer}
    (le : i≤j) (m : j∈d.as) (ok : checkOffer M B rs false (d.item j l)=true) :
    d.outer M B i=true := by
  have p := prefix_le le m
  simp only [outer,checkOffer,item,val,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  omega
#print axioms Grid.outer_ok

theorem Grid.loop_eq (d : Grid) (M B : Nat) (rs : List Layer) :
    d.loop M B rs=((d.as.flatMap fun a => d.ls.map (d.item a))).filter
      (checkOffer M B rs false) := by
  rw [Grid.loop]
  split
  · rename_i over
    symm
    apply List.filter_eq_nil_iff.mpr
    intro v mv ok
    obtain ⟨a,_,m⟩ := List.mem_flatMap.mp mv
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp m
    simp only [checkOffer,item,val,Bool.and_eq_true,decide_eq_true_eq] at ok
    omega
  rw [cut_before (l:=d.as) _ _ _ (List.pairwise_lt_range.imp Nat.le_of_lt)]
  · rw [flat_filter,flat_filter d.as (fun a => d.ls.map (d.item a))]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro a _
    have eq := cut_before (d.inner M B rs a) (fun l => [d.item a l])
      (checkOffer M B rs false) (l:=d.ls) (List.pairwise_lt_range.imp Nat.le_of_lt) (by
        intro i _ j mj le v m
        rw [List.mem_singleton] at m
        subst v
        exact d.inner_ok le mj)
    have one (l : List Nat) : l.flatMap (fun j => [d.item a j])=l.map (d.item a) := by
      induction l <;> simp_all only [List.flatMap_nil,List.map_nil,List.flatMap_cons,
        List.map_cons,List.cons_append,List.nil_append]
    rw [one,one] at eq
    exact eq
  intro i _ j mj le v m
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp m
  exact d.outer_ok le mj
#print axioms Grid.loop_eq

theorem cppPrefix_len (l : List Nat) : (cppPrefix l).length=l.length+1 := by
  rw [cppPrefix,(running_spec _ _).1,ordered,(nearest_perm _ _).length_eq]
#print axioms cppPrefix_len

def paymentGrid (v : Bins) (d base : Nat) (r z : Pay) (need : Bool) : Grid :=
  ⟨cppRow v d r z true,cppRow v d r z false,(cppParking v d base r z).toNat,payFront r z,need⟩

theorem grid_items (v : Bins) (d base : Nat) (r z : Pay) (need : Bool)
    (nz : z≠Pay.NONE → 0<d)
    (ok : P2775Temporal.discount r z≤v.prefixSum (payCounts r z)+extras (d+1) r z) :
    let q := paymentGrid v d base r z need
    (q.as.flatMap fun a => q.ls.map (q.item a))=
      (List.range ((priceRow v (d+1) r z true).length+1)).flatMap fun a =>
        (List.range ((priceRow v (d+1) r z false).length+1)).map fun l =>
          (EntryState.mk a l (-(payFront r z:Int)) need,entryPrice v (d+1) base r z a l) := by
  intro q
  have a := row_perm v d r z true nz
  have b := row_perm v d r z false nz
  simp only [q,Grid.as,Grid.ls,paymentGrid,cppPrefix_len,← a.length_eq,← b.length_eq]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i mi
  apply List.map_congr_left
  intro j mj
  have i' := read_prefix a (Nat.le_of_lt_succ (List.mem_range.mp mi))
  have j' := read_prefix b (Nat.le_of_lt_succ (List.mem_range.mp mj))
  simp only [Grid.item,Grid.val,i',j',park_amount _ _ _ _ _ ok,
    entryPrice,parkAmount,numericFee,Prod.mk.injEq,true_and]
  omega
#print axioms grid_items
end Scan
end P2775Temporal
