import StationTables
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

variable {xs ys zs l l' : List Nat} {f : Nat → Nat} {e e' : Nat}

def bill (xs : List Nat) (k : Nat) := weight id ((nearest id xs).take k)

theorem perm_prefix (ord : xs.Pairwise (fun x y => f x ≤ f y))
    (perm : xs.Perm (ys++zs)) : weight f (xs.take ys.length) ≤ weight f ys := by
  have len := perm.length_eq
  rw [List.length_append] at len
  obtain ⟨t,_,tight⟩ := prefix_tight ord (k:=ys.length) (by omega) (t:=0) (fun _ _ => Nat.zero_le _)
  have eq : weight (credit f t) xs=weight (credit f t) (ys++zs) := weight_perm perm _
  rw [eq,weight_append] at tight
  have := price_floor f t ys
  omega

theorem sorted_bill (ord : xs.Pairwise (fun x y => x≤y)) (perm : xs.Perm ys)
    (cap : k≤ys.length) : weight id (xs.take k)=bill ys k := by
  have aux : ∀ l r : List Nat, l.Pairwise (fun x y => id x≤id y) → l.Perm r →
      k≤r.length → weight id (l.take k)≤weight id (r.take k) := by
    intro l r hl p b
    have u := perm_prefix hl (ys:=r.take k) (zs:=r.drop k) (by rwa [List.take_append_drop])
    rwa [List.length_take,Nat.min_eq_left b] at u
  have p := perm.trans (nearest_perm id ys).symm
  exact Nat.le_antisymm (aux _ _ ord p (by rwa [(nearest_perm _ _).length_eq]))
    (aux _ _ (nearest_order id ys) p.symm (by rwa [perm.length_eq]))

theorem rank_bill {w : List Supply} (p : (rates T s w).Perm xs) (k : Nat) :
    ((rankStock T s w).take k).length=k ↔ k≤xs.length := by
  have eq := p.length_eq
  simp only [rates,List.length_map] at eq
  rw [List.length_take,(rank_perm _ _ _).length_eq,eq]
  omega

theorem stock_bill {w : List Supply} (p : (rates T s w).Perm xs) (cap : k≤xs.length) :
    depthSum T s ((rankStock T s w).take k)=bill xs k := by
  have order := List.sorted_mergeSort
    (le:=fun b c : Supply => decide (T.cutTree.distance s b.2 ≤ T.cutTree.distance s c.2))
    (by intro i j k; simp; omega) (by intro i j; simp; omega) w
  have ord : (rates T s (rankStock T s w)).Pairwise (fun x y => x≤y) :=
    List.pairwise_map.mpr (List.pairwise_map.mpr (order.imp fun h => of_decide_eq_true h))
  have a := sorted_bill ord ((((rank_perm T s w).map Prod.snd).map _).trans p) cap
  simpa only [depthSum,rates,weight,List.map_id,List.map_take] using a

-- The allowance e is the saving on the already paid items.
structure Cheaper (xs ys : List Nat) (e : Nat) : Prop where
  size : xs.length=ys.length
  bound : ∀ t, weight (credit id t) xs ≤ weight (credit id t) ys + e

theorem Cheaper.add (a : Cheaper xs ys e) (b : Cheaper l l' e') :
    Cheaper (xs++l) (ys++l') (e+e') := by
  refine ⟨by simp [a.size,b.size],fun t => ?_⟩
  rw [weight_append,weight_append]
  have := a.bound t
  have := b.bound t
  omega

theorem Cheaper.keep (xs : List Nat) (e : Nat) : Cheaper xs xs e :=
  ⟨rfl,fun _ => Nat.le_add_right _ _⟩

theorem Cheaper.prefix (a : Cheaper xs ys e) (cap : k≤xs.length) :
    bill ys k≤bill xs k+e := by
  obtain ⟨t,_,tight⟩ := prefix_tight (nearest_order id ys) (k:=k)
    (by rwa [(nearest_perm _ _).length_eq,← a.size]) (t:=0) (fun _ _ => Nat.zero_le _)
  have lo := price_floor id t ((nearest id xs).take k)
  rw [List.length_take,(nearest_perm _ _).length_eq,Nat.min_eq_left cap] at lo
  have credit_eq (zs : List Nat) : weight (credit id t) (nearest id zs)=weight (credit id t) zs :=
    weight_perm (nearest_perm _ _) _
  have split : weight (credit id t) xs =
      weight (credit id t) ((nearest id xs).take k)+weight (credit id t) ((nearest id xs).drop k) := by
    rw [← weight_append,List.take_append_drop,credit_eq]
  rw [credit_eq] at tight
  have := a.bound t
  unfold bill
  omega

#print axioms perm_prefix
#print axioms sorted_bill
#print axioms rank_bill
#print axioms stock_bill
#print axioms Cheaper.add
#print axioms Cheaper.keep
#print axioms Cheaper.prefix

end P2775Temporal
