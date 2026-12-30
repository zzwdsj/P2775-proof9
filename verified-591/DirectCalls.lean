import InitRead
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

def running : List Nat → Nat → List Nat
  | [],v => [v]
  | x::l,v => v::running l (v+x)

theorem running_spec (l : List Nat) (v : Nat) :
    (running l v).length=l.length+1 ∧
    ∀ k≤l.length, (running l v)[k]?=some (v+(l.take k).sum) := by
  induction l generalizing v with
  | nil => simp [running]
  | cons x l ih =>
    rw [running,List.length_cons,List.length_cons,(ih _).1]
    refine ⟨rfl,?_⟩
    intro k hk
    cases k with
    | zero => simp
    | succ k =>
      rw [List.getElem?_cons_succ,(ih _).2 k (by omega),List.take_succ_cons,List.sum_cons,
        Nat.add_assoc]
#print axioms running_spec

def directCalls (base : List Nat) : Calls :=
  let p := running (nearest id base) 0
  (List.range p.length).map fun l => (⟨0,l,0,false⟩,p[l]?.getD 0+l)

def DirectPrice (T : RootedTree) (s : Nat) (A : Holes) : Prices := fun t n =>
  t.need=false ∧ t.a=0 ∧ t.b=0 ∧ t.l≤(rearPoints T s A).length ∧ n=lockedPrice T s A t.l

theorem direct_calls {A : Holes} {base : List Nat}
    (perm : base.Perm ((rearPoints T s A).map (T.cutTree.distance s))) :
    pricesOf (directCalls base)=DirectPrice T s A := by
  let f := T.cutTree.distance s
  let v := rearPoints T s A
  let p := running (nearest id base) 0
  have len : (nearest id base).length=v.length := by
    rw [(nearest_perm _ _).length_eq,perm.length_eq,List.length_map]
  have lp : p.length=v.length+1 := (running_spec _ _).1.trans (by rw [len])
  have fee (l) (h : l≤v.length) : p[l]?.getD 0+l=lockedPrice T s A l := by
    have ord : ((nearest f v).map f).Pairwise (fun x y => x≤y) :=
      List.pairwise_map.mpr (nearest_order f v)
    have eq := sorted_bill ord (((nearest_perm f v).map f).trans perm.symm)
      (k:=l) (by rw [perm.length_eq,List.length_map]; exact h)
    unfold p
    rw [(running_spec _ _).2 _ (by omega)]
    simp [lockedPrice,bill,weight,List.map_take,f,v,Function.comp_def] at eq ⊢
    exact eq.symm
  funext t c
  apply propext
  change (t,c)∈((List.range p.length).map fun l => (EntryState.mk 0 l 0 false,p[l]?.getD 0+l)) ↔ _
  rw [List.mem_map,lp]
  constructor
  · rintro ⟨l,m,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have h := Nat.le_of_lt_succ (List.mem_range.mp m)
    exact ⟨rfl,rfl,rfl,h,fee _ h⟩
  · rcases t with ⟨a,l,b,d⟩
    simp only [DirectPrice]
    rintro ⟨rfl,rfl,rfl,h,rfl⟩
    exact ⟨l,List.mem_range.mpr (Nat.lt_succ_of_le h),Prod.ext rfl (fee _ h)⟩
#print axioms direct_calls
end Scan
end P2775Temporal
