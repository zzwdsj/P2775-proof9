import AFEntryPrice
namespace P2775Temporal.AFBridge
open Scan

def signedDepth (free occupied : List Nat) : List Int :=
  free.reverse.map (fun x : Nat=>-(x:Int)) ++ occupied.map Int.ofNat

def signedTake (xs : List Int) (m : Nat) : Nat × List Nat :=
  ((((xs.take m).filter (fun x=>0≤x)).map Int.natAbs).sum +
  (((xs.drop m).filter (fun x=>x<0)).map Int.natAbs).sum,
  ordered ((xs.take m).map Int.natAbs))

theorem neg_filter_all (xs : List Nat) (pos : ∀ x∈xs, 0<x) :
    (xs.map (fun x : Nat=>-(x:Int))).filter (fun x=>x<0)=xs.map (fun x : Nat=>-(x:Int)) := by
  apply List.filter_eq_self.mpr
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have p:=pos y hy
  simp
  omega

theorem neg_filter_none (xs : List Nat) (pos : ∀ x∈xs, 0<x) :
    (xs.map (fun x : Nat=>-(x:Int))).filter (fun x=>0≤x)=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have p:=pos y hy
  simp
  omega

theorem occ_filter_all (xs : List Nat) :
    (xs.map Int.ofNat).filter (fun x=>0≤x)=xs.map Int.ofNat := by
  apply List.filter_eq_self.mpr
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  simp

theorem occ_filter_none (xs : List Nat) :
    (xs.map Int.ofNat).filter (fun x=>x<0)=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  simp

theorem abs_neg_map (xs : List Nat) :
    (xs.map (fun x : Nat=>-(x:Int))).map Int.natAbs=xs := by
  simp [List.map_map,Function.comp_def]

theorem abs_pos_map (xs : List Nat) :
    (xs.map Int.ofNat).map Int.natAbs=xs := by
  simp [List.map_map,Function.comp_def]

theorem signedTake_low (free occupied : List Nat) (m : Nat)
    (pos : ∀ x∈free, 0<x) (cap : m≤free.length)
    (ord : free.Pairwise (fun x y=>x≤y)) :
    signedTake (signedDepth free occupied) m=cppAdjust free occupied m := by
  unfold signedTake signedDepth cppAdjust
  rw [if_pos (by omega),List.take_append_of_le_length (by simpa),List.drop_append_of_le_length (by simpa),
    ← List.map_take,← List.map_drop,List.filter_append,occ_filter_none]
  have pt : ∀ x∈free.reverse.take m, 0<x := fun x hx=>pos x (List.mem_reverse.mp (List.mem_of_mem_take hx))
  have pd : ∀ x∈free.reverse.drop m, 0<x := fun x hx=>pos x (List.mem_reverse.mp (List.mem_of_mem_drop hx))
  rw [neg_filter_none _ pt,neg_filter_all _ pd]
  simp only [List.map_nil,List.sum_nil,List.append_nil,Nat.zero_add,abs_neg_map]
  rw [List.take_reverse,List.drop_reverse]
  have idx : ((free.length:Int)-m).toNat=free.length-m := by omega
  rw [idx]
  have e : (free.take (free.length-m)).reverse.sum=(free.take (free.length-m)).sum := by
    simpa [weight] using weight_perm (List.reverse_perm (free.take (free.length-m))) id
  have so : ordered (free.drop (free.length-m)).reverse=free.drop (free.length-m) := by
    rw [ordered_perm (List.reverse_perm _)]
    apply List.Perm.eq_of_sorted (le:=fun a b : Nat=>a≤b) (fun _ _ _ _=>Nat.le_antisymm)
      (nearest_order id _) (ord.sublist (List.drop_sublist _ _))
    exact nearest_perm _ _
  simp [e,so]

theorem signedTake_high (free occupied : List Nat) (m : Nat)
    (pos : ∀ x∈free, 0<x) (cap : free.length<m) :
    signedTake (signedDepth free occupied) m=cppAdjust free occupied m := by
  unfold signedTake signedDepth cppAdjust
  rw [if_neg (by omega)]
  have len : (free.reverse.map (fun x : Nat=>-(x:Int))).length=free.length := by simp
  have tk := List.take_append (l₁:=free.reverse.map (fun x : Nat=>-(x:Int))) (l₂:=occupied.map Int.ofNat) (m-free.length)
  have dk := List.drop_append (l₁:=free.reverse.map (fun x : Nat=>-(x:Int))) (l₂:=occupied.map Int.ofNat) (m-free.length)
  rw [len,show free.length+(m-free.length)=m by omega] at tk dk
  rw [tk,dk,← List.map_take,← List.map_drop,List.filter_append,
      occ_filter_all,occ_filter_none,neg_filter_none]
  · simp only [List.nil_append,List.map_nil,List.sum_nil,Nat.add_zero,List.map_append,abs_neg_map,abs_pos_map]
    have idx : (-((free.length:Int)-m)).toNat=m-free.length := by omega
    rw [idx,ordered_perm ((List.reverse_perm free).append_right _)]
  · intro x hx
    exact pos x (List.mem_reverse.mp hx)
theorem signedTake_eq (free occupied : List Nat) (m : Nat)
    (pos : ∀ x∈free, 0<x) (ord : free.Pairwise (fun x y=>x≤y)) :
    signedTake (signedDepth free occupied) m=cppAdjust free occupied m := by
  by_cases h : m≤free.length
  · exact signedTake_low _ _ _ pos h ord
  · exact signedTake_high _ _ _ pos (by omega)

#print axioms signedTake_low
#print axioms signedTake_high
#print axioms signedTake_eq
theorem signed_sorted {free occupied : List Nat}
    (fo : free.Pairwise (fun a b=>a≤b)) (oo : occupied.Pairwise (fun a b=>a≤b)) :
    (signedDepth free occupied).Pairwise (fun a b=>a≤b) := by
  apply List.pairwise_append.mpr
  refine ⟨?_,?_,?_⟩
  · rw [List.pairwise_map,List.pairwise_reverse]
    exact fo.imp (by intro a b le; omega)
  · rw [List.pairwise_map]
    exact oo.imp (by intro a b le; exact Int.ofNat_le.mpr le)
  · intro a ma b mb
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp ma
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mb
    change -(x:Int)≤(y:Int)
    omega

theorem signed_sorted_unique {free occupied : List Nat} {xs : List Int}
    (fo : free.Pairwise (fun a b=>a≤b)) (oo : occupied.Pairwise (fun a b=>a≤b))
    (so : xs.Pairwise (fun a b=>a≤b))
    (p : xs.Perm (free.map (fun x : Nat=>-(x:Int))++occupied.map Int.ofNat)) :
    xs=signedDepth free occupied := by
  exact List.Perm.eq_of_sorted (le:=fun a b : Int=>a≤b)
    (fun a b _ _ h g=>by omega) so (signed_sorted fo oo)
    (p.trans (((List.reverse_perm free).map (fun x : Nat=>-(x:Int))).append_right _).symm)

theorem signed_free_count {free occupied : List Nat} (pos : ∀ x∈free, 0<x) :
    ((signedDepth free occupied).filter (fun x=>x<0)).length=free.length := by
  unfold signedDepth
  rw [List.filter_append,occ_filter_none,neg_filter_all]
  · simp
  · intro x hx
    exact pos x (List.mem_reverse.mp hx)

def freePrefix (xs : List Int) : Nat :=
  ((xs.takeWhile (fun x=>x<0))).length

theorem takeWhile_append_prefix {α : Type} (p : α→Bool) (l r : List α)
    (all : ∀ x∈l, p x=true) :
    (l++r).takeWhile p=l++r.takeWhile p := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have a' := all a (by simp)
    simp [List.takeWhile,a',ih (fun x hx=>all x (by simp [hx]))]

theorem takeWhile_none {α : Type} (p : α→Bool) (xs : List α)
    (none : ∀ x∈xs, p x=false) : xs.takeWhile p=[] := by
  cases xs with
  | nil => rfl
  | cons a as => simp [List.takeWhile,none a (by simp)]

theorem freePrefix_eq {free occupied : List Nat} (pos : ∀ x∈free, 0<x) :
    freePrefix (signedDepth free occupied)=free.length := by
  unfold freePrefix signedDepth
  rw [takeWhile_append_prefix]
  · rw [takeWhile_none]
    · simp
    · intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      simp
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have q := pos y (List.mem_reverse.mp hy)
    simp
    omega

#print axioms signed_sorted
#print axioms signed_sorted_unique
#print axioms signed_free_count
#print axioms freePrefix_eq
theorem sortedBill_append (xs ys : List Nat) 
    (ord : xs.Pairwise (fun a b=>a≤b)) (ord' : ys.Pairwise (fun a b=>a≤b))
    (lo : ∀ a∈xs, ∀ b∈ys, a≤b) :
    bill (xs++ys) xs.length=xs.sum := by
  have o := List.pairwise_append.mpr ⟨ord,ord',lo⟩
  have eq := sorted_bill o (List.Perm.refl _) (k:=xs.length) (by simp)
  rw [List.take_append_of_le_length (by omega),List.take_length] at eq
  simpa [weight] using eq.symm

theorem weight_perm_sum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum=ys.sum := by
  simpa [weight] using weight_perm p id

theorem bill_insert_exact (pre tail : List Nat) (w x : Nat)
    (ord : (pre++w::tail).Pairwise (fun a b=>a≤b)) :
    (bill (x::pre++w::tail) (pre.length+1) : Int) =
      (bill (pre++w::tail) (pre.length+1) : Int) - max 0 ((w:Int)-x) := by
  have o := List.pairwise_append.mp ord
  have hd := List.pairwise_cons.mp o.2.1
  have p : (pre++[w]).Pairwise (fun a b=>a≤b) := by
    apply List.pairwise_append.mpr
    refine ⟨o.1,by simp,?_⟩
    intro a ha b hb
    have : b=w := by simpa using hb
    subst b
    exact o.2.2 a ha w (by simp)
  have old : bill (pre++w::tail) (pre.length+1)=pre.sum+w := by
    have eq := sorted_bill ord (List.Perm.refl _) (k:=pre.length+1) (by simp)
    rw [List.take_append] at eq
    have ss : (pre++[w]).sum=pre.sum+w := by simpa [weight] using weight_append id pre [w]
    simpa [weight,ss] using eq.symm
  rw [old]
  by_cases hx : x≤w
  · let z := nearest id (x::pre)
    have zp : z.Perm (x::pre) := nearest_perm _ _
    have zo : z.Pairwise (fun a b=>a≤b) := nearest_order _ _
    have l : z.length=pre.length+1 := by simp [zp.length_eq]
    have bound : ∀ a∈z, ∀ b∈w::tail, a≤b := by
      intro a ha b hb
      rcases List.mem_cons.mp (zp.mem_iff.mp ha) with rfl|ha
      · rcases List.mem_cons.mp hb with rfl|hb
        · exact hx
        · exact Nat.le_trans hx (hd.1 b hb)
      · exact o.2.2 a ha b hb
    have e := sortedBill_append z (w::tail) zo o.2.1 bound
    have eq := bill_perm (zp.append_right (w::tail)).symm (pre.length+1) (by simp [l])
    rw [l] at e
    change (bill (x::pre++w::tail) (pre.length+1):Int)=_
    rw [eq,e]
    have s := weight_perm_sum zp
    simp at s
    simp [Int.max_def]
    omega
  · let z := nearest id (x::tail)
    have zp : z.Perm (x::tail) := nearest_perm _ _
    have zo : z.Pairwise (fun a b=>a≤b) := nearest_order _ _
    have bound : ∀ a∈pre++[w], ∀ b∈z, a≤b := by
      intro a ha b hb
      rcases List.mem_append.mp ha with ha|ha
      · rcases List.mem_cons.mp (zp.mem_iff.mp hb) with rfl|hb
        · have w' := o.2.2 a ha w (by simp)
          omega
        · exact o.2.2 a ha b (by simp [hb])
      · have : a=w := by simpa using ha
        subst a
        rcases List.mem_cons.mp (zp.mem_iff.mp hb) with rfl|hb
        · omega
        · exact hd.1 b hb
    have e := sortedBill_append (pre++[w]) z p zo bound
    have pp : (x::pre++w::tail).Perm ((pre++[w])++z) := by
      have q : (x::pre++w::tail).Perm (pre++[w]++(x::tail)) := by
        simpa [List.append_assoc] using (List.perm_middle (a:=x) (l₁:=pre++[w]) (l₂:=tail)).symm
      exact q.trans (zp.symm.append_left (pre++[w]))
    have eq := bill_perm pp (pre.length+1) (by simp)
    have e' : bill ((pre++[w])++z) (pre.length+1)=pre.sum+w := by
      have ss : (pre++[w]).sum=pre.sum+w := by simpa [weight] using weight_append id pre [w]
      simpa [ss] using e
    rw [eq,e']
    simp [Int.max_def]
    omega
#print axioms bill_insert_exact
def absI (x : Int) := max x (-x)
def signedDelta (x lam shift : Int) := x-max 0 (lam-shift-absI x)

theorem signedDelta_mono {x y lam mu shift : Int} (xy : x≤y) (lm : mu≤lam) :
    signedDelta x lam shift≤signedDelta y mu shift := by
  simp only [signedDelta,absI,Int.max_def]
  repeat' first | omega | split

theorem signedDelta_rank {x lam mu shift : Int} (lm : lam≤mu) :
    signedDelta x mu shift≤signedDelta x lam shift := by
  simp only [signedDelta,absI,Int.max_def]
  repeat' first | omega | split

theorem signed_abs (x : Int) : (x.natAbs:Int)=absI x := by
  cases x <;> simp [absI,Int.max_def] <;> omega

def prepFee (pre post : List Int) : Nat :=
  ((pre.filter (fun x=>0≤x)).map Int.natAbs).sum+
  ((post.filter (fun x=>x<0)).map Int.natAbs).sum

theorem prepFee_insert (pre post : List Int) (x : Int) :
    (prepFee (pre++[x]) post:Int) - prepFee pre (x::post)=x := by
  unfold prepFee
  rw [List.filter_append,List.map_append]
  by_cases pos : 0≤x
  · simp [pos,show ¬x<0 by omega]
    have e : (((pre.filter (fun x=>0≤x)).map Int.natAbs)++[x.natAbs]).sum =
        ((pre.filter (fun x=>0≤x)).map Int.natAbs).sum + x.natAbs := by
      simpa [weight] using weight_append id ((pre.filter (fun x=>0≤x)).map Int.natAbs) [x.natAbs]
    rw [e]
    simp [Int.natCast_add,signed_abs,absI,Int.max_def]
    omega
  · have neg : x<0 := by omega
    simp [pos,neg]
    have e := signed_abs x
    simp [absI,Int.max_def] at e
    omega

theorem insertion_delta (pre post : List Int) (prior tail : List Nat) (x : Int) (d w : Nat)
    (ord : (prior++w::tail).Pairwise (fun a b=>a≤b)) :
    (prepFee (pre++[x]) post:Int)+bill ((d+x.natAbs)::prior++w::tail) (prior.length+1)-
      ((prepFee pre (x::post):Int)+bill (prior++w::tail) (prior.length+1))=
      signedDelta x w d := by
  have p := prepFee_insert pre post x
  have q := bill_insert_exact prior tail w (d+x.natAbs) ord
  have eq := signed_abs x
  unfold signedDelta
  simp only [Int.natCast_add] at q
  rw [eq] at q
  have e : max 0 ((w:Int)-((d:Int)+absI x))=max 0 ((w:Int)-d-absI x) := by
    simp [Int.max_def]
    repeat' first | omega | split
  rw [e] at q
  omega

#print axioms signedDelta_mono
#print axioms signedDelta_rank
#print axioms prepFee_insert
#print axioms insertion_delta
theorem kth_count {xs : List Nat} (ord : xs.Pairwise (fun a b=>a≤b)) {i w : Nat}
    (cap : i<xs.length) :
    xs[i]?.getD 0≤w ↔ i<xs.countP (fun x=>x≤w) := by
  induction xs generalizing i with
  | nil => simp at cap
  | cons a as ih =>
    obtain ⟨hd,tl⟩ := List.pairwise_cons.mp ord
    by_cases h : a≤w
    · cases i with
      | zero => simp [h,List.countP_cons]
      | succ i =>
        have c : i<as.length := by simpa using cap
        simp [List.countP_cons,h]
        exact ih tl c
    · have z : as.countP (fun x=>x≤w)=0 := by
        rw [List.countP_eq_length_filter,List.filter_eq_nil_iff.mpr]
        · rfl
        · intro x hx
          have z := hd x hx
          simp
          omega
      cases i with
      | zero => simp [h,z,List.countP_cons]
      | succ i =>
        have c : i<as.length := by simpa using cap
        have e := ih tl c
        simp [List.countP_cons,h,z] at e ⊢
        exact e

theorem ordered_kth_insert (xs : List Nat) (x : Nat) (i : Nat) (cap : i<xs.length) :
    (ordered (x::xs))[i]?.getD 0≤(ordered xs)[i]?.getD 0 := by
  unfold ordered
  let w := (nearest id xs)[i]?.getD 0
  have p : (nearest id xs).length=xs.length := (nearest_perm _ _).length_eq
  have q : (nearest id (x::xs)).length=(x::xs).length := (nearest_perm _ _).length_eq
  have c := (kth_count (nearest_order id xs) (i:=i) (w:=w) (by omega)).mp (show (nearest id xs)[i]?.getD 0≤w by omega)
  have d := (nearest_perm id xs).countP_eq (fun z=>decide (z≤w))
  have e := (nearest_perm id (x::xs)).countP_eq (fun z=>decide (z≤w))
  have m : i<(ordered (x::xs)).countP (fun z=>z≤w) := by
    change i<(nearest id (x::xs)).countP (fun z=>decide (z≤w))
    rw [e,List.countP_cons]
    change i<(nearest id xs).countP (fun z=>decide (z≤w)) at c
    rw [d] at c
    omega
  exact (kth_count (nearest_order id (x::xs)) (by simp at q; omega)).mpr m

theorem ordered_kth_rank (xs : List Nat) (i j : Nat) (ij : i≤j) (cap : j<xs.length) :
    (ordered xs)[i]?.getD 0≤(ordered xs)[j]?.getD 0 := by
  have p : (ordered xs).length=xs.length := (nearest_perm _ _).length_eq
  have ci : i<(ordered xs).length := by omega
  have cj : j<(ordered xs).length := by omega
  rw [List.getElem?_eq_getElem ci,List.getElem?_eq_getElem cj]
  simp only [Option.getD_some]
  by_cases h : i=j
  · subst j
    omega
  · exact (List.pairwise_iff_getElem.mp (nearest_order id xs)) i j ci cj (by omega)

#print axioms kth_count
#print axioms ordered_kth_insert
#print axioms ordered_kth_rank
theorem bill_insert_kth (xs : List Nat) (x i : Nat) (cap : i<xs.length) :
    (bill (x::xs) (i+1):Int)=(bill xs (i+1):Int)-
      max 0 (((ordered xs)[i]?.getD 0:Int)-x) := by
  let ys := ordered xs
  have yp : ys.Perm xs := nearest_perm _ _
  have ord : ys.Pairwise (fun a b=>a≤b) := nearest_order _ _
  have len := yp.length_eq
  have ci : i<ys.length := by omega
  have de : ys.take i ++ ys[i]::ys.drop (i+1)=ys := by
    rw [← List.drop_eq_getElem_cons ci,List.take_append_drop]
  have o : (ys.take i++ys[i]::ys.drop (i+1)).Pairwise (fun a b=>a≤b) := by rw [de]; exact ord
  have e := bill_insert_exact (ys.take i) (ys.drop (i+1)) ys[i] x o
  rw [List.cons_append,de] at e
  have tl : (ys.take i).length=i := by simp [List.length_take,Nat.min_eq_left (by omega : i≤ys.length)]
  rw [tl] at e
  have aa := bill_perm (yp.cons x) (i+1) (by simp; omega)
  have bb := bill_perm yp (i+1) (by omega)
  rw [aa,bb] at e
  change (bill (x::xs) (i+1):Int)=_ - max 0 (((ys[i]?.getD 0):Int)-x)
  rw [List.getElem?_eq_getElem ci]
  simpa using e
#print axioms bill_insert_kth
def prefixStock (xs : List Int) (d : Nat) (fixed : List Nat) (m : Nat) :=
  fixed++(xs.take m).map (fun x=>d+x.natAbs)

def prefixCost (xs : List Int) (d : Nat) (fixed : List Nat) (m i : Nat) : Int :=
  (prepFee (xs.take m) (xs.drop m):Int)+bill (prefixStock xs d fixed m) i

theorem stock_insert (xs : List Int) (d : Nat) (fixed : List Nat) (m : Nat) (cap : m<xs.length) :
    (prefixStock xs d fixed (m+1)).Perm ((d+xs[m].natAbs)::prefixStock xs d fixed m) := by
  simp only [prefixStock,List.take_succ,List.getElem?_eq_getElem cap,Option.toList_some,
    List.map_append,List.map_cons,List.map_nil,List.append_assoc]
  rw [← List.append_assoc]
  exact List.perm_append_comm

theorem prefix_prep_change (xs : List Int) (m : Nat) (cap : m<xs.length) :
    (prepFee (xs.take (m+1)) (xs.drop (m+1)):Int)-prepFee (xs.take m) (xs.drop m)=xs[m] := by
  rw [List.take_succ,List.getElem?_eq_getElem cap,List.drop_eq_getElem_cons cap]
  exact prepFee_insert (xs.take m) (xs.drop (m+1)) xs[m]

theorem prefix_diff_zero (xs : List Int) (d : Nat) (fixed : List Nat) (m : Nat) (cap : m<xs.length) :
    prefixCost xs d fixed (m+1) 0-prefixCost xs d fixed m 0=xs[m] := by
  simp [prefixCost,bill,weight]
  exact prefix_prep_change xs m cap

theorem prefix_diff (xs : List Int) (d : Nat) (fixed : List Nat) (m i : Nat)
    (cap : m<xs.length) (rank : i<(prefixStock xs d fixed m).length) :
    prefixCost xs d fixed (m+1) (i+1)-prefixCost xs d fixed m (i+1)=
      signedDelta xs[m] ((ordered (prefixStock xs d fixed m))[i]?.getD 0) d := by
  have a := prefix_prep_change xs m cap
  have b := bill_insert_kth (prefixStock xs d fixed m) (d+xs[m].natAbs) i rank
  have p := stock_insert xs d fixed m cap
  have e := bill_perm p (i+1) (by simp; omega)
  unfold prefixCost signedDelta
  rw [e,b]
  have ab := signed_abs xs[m]
  simp only [Int.natCast_add]
  have ee : max 0 (((ordered (prefixStock xs d fixed m))[i]?.getD 0:Int)-(d+ (xs[m].natAbs:Int)))=
      max 0 (((ordered (prefixStock xs d fixed m))[i]?.getD 0:Int)-d-absI xs[m]) := by
    rw [ab]
    simp only [Int.max_def]
    repeat' first | omega | split
  rw [ee]
  omega

theorem stock_kth_decrease (xs : List Int) (d : Nat) (fixed : List Nat) (m i : Nat)
    (cap : m<xs.length) (rank : i<(prefixStock xs d fixed m).length) :
    (ordered (prefixStock xs d fixed (m+1)))[i]?.getD 0≤(ordered (prefixStock xs d fixed m))[i]?.getD 0 := by
  rw [ordered_perm (stock_insert xs d fixed m cap)]
  exact ordered_kth_insert _ _ _ rank

#print axioms stock_insert
#print axioms prefix_prep_change
#print axioms prefix_diff_zero
#print axioms prefix_diff
#print axioms stock_kth_decrease
theorem prefixStock_length (xs : List Int) (d m : Nat) (fixed : List Nat)
    (cap : m≤xs.length) : (prefixStock xs d fixed m).length=fixed.length+m := by
  simp [prefixStock,List.length_take,Nat.min_eq_left cap]

theorem prefix_convex_adj (xs : List Int) (d m i : Nat) (fixed : List Nat)
    (ord : xs.Pairwise (fun a b=>a≤b)) (cap : m+1<xs.length)
    (rank : i≤(prefixStock xs d fixed m).length) :
    prefixCost xs d fixed (m+1) i-prefixCost xs d fixed m i≤
    prefixCost xs d fixed (m+2) i-prefixCost xs d fixed (m+1) i := by
  have cm : m<xs.length := by omega
  have xle := List.pairwise_iff_getElem.mp ord m (m+1) cm cap (by omega)
  cases i with
  | zero => rw [prefix_diff_zero _ _ _ _ cm,prefix_diff_zero _ _ _ _ cap]; exact xle
  | succ i =>
    have len := prefixStock_length xs d m fixed (by omega)
    have len' := prefixStock_length xs d (m+1) fixed (by omega)
    have r : i<(prefixStock xs d fixed m).length := by omega
    have r' : i<(prefixStock xs d fixed (m+1)).length := by omega
    rw [prefix_diff _ _ _ _ _ cm r,prefix_diff _ _ _ _ _ cap r']
    exact signedDelta_mono xle (by exact Int.ofNat_le.mpr (stock_kth_decrease xs d fixed m i cm r))

theorem prefix_rank_adj (xs : List Int) (d m i : Nat) (fixed : List Nat)
    (cap : m<xs.length) (rank : i+1≤(prefixStock xs d fixed m).length) :
    prefixCost xs d fixed (m+1) (i+1)-prefixCost xs d fixed m (i+1)≤
    prefixCost xs d fixed (m+1) i-prefixCost xs d fixed m i := by
  cases i with
  | zero =>
    rw [prefix_diff_zero _ _ _ _ cap,prefix_diff _ _ _ _ _ cap (by omega)]
    unfold signedDelta
    simp only [Int.max_def]
    split <;> omega
  | succ i =>
    rw [prefix_diff _ _ _ _ _ cap (by omega),prefix_diff _ _ _ _ _ cap (by omega)]
    exact signedDelta_rank (Int.ofNat_le.mpr (ordered_kth_rank _ _ _ (by omega) (by omega)))

#print axioms prefix_convex_adj
#print axioms prefix_rank_adj
def entryCurve (peer arm : List Int) (fixed : List Nat) (d H start v i m : Nat) : Int :=
  prefixCost peer d fixed (H-m) i +
    prefixCost arm (d+1) [d+1] (m-1) v + absI ((m:Int)-start)

theorem abs_v_adj (m start : Nat) :
    absI (((m+1:Nat):Int)-start)-absI ((m:Int)-start)≤
    absI (((m+2:Nat):Int)-start)-absI (((m+1:Nat):Int)-start) := by
  simp only [absI,Int.max_def,Int.natCast_add]
  repeat' first | omega | split

theorem curve_convex_adj (peer arm : List Int) (fixed : List Nat) (d H start v i m : Nat)
    (po : peer.Pairwise (fun a b=>a≤b)) (ao : arm.Pairwise (fun a b=>a≤b))
    (ml : 1≤m) (mh : m+2≤H) (pc : H-m≤peer.length) (ac : m+1≤arm.length)
    (ir : i≤fixed.length+H-(m+2)) (vr : v≤m) :
    entryCurve peer arm fixed d H start v i (m+1)-entryCurve peer arm fixed d H start v i m≤
    entryCurve peer arm fixed d H start v i (m+2)-entryCurve peer arm fixed d H start v i (m+1) := by
  let g := H-(m+2)
  have g1 : g+1=H-(m+1) := by dsimp [g]; omega
  have g2 : g+2=H-m := by dsimp [g]; omega
  have pl := prefixStock_length peer d g fixed (by omega)
  have pp := prefix_convex_adj peer d g i fixed po (by omega) (by omega)
  rw [g1,g2] at pp
  dsimp [g] at pp
  have al := prefixStock_length arm (d+1) (m-1) [d+1] (by omega)
  have ap := prefix_convex_adj arm (d+1) (m-1) v [d+1] ao (by omega) (by simp at al; omega)
  have e1 : m-1+1=m+1-1 := by omega
  have e2 : m-1+2=m+2-1 := by omega
  rw [e1,e2] at ap
  have q := abs_v_adj m start
  unfold entryCurve
  change _≤_
  omega

theorem curve_rank_adj (peer arm : List Int) (fixed : List Nat) (d H start v i m : Nat)
    (_ml : 1≤m) (mh : m+1≤H) (pc : H-m≤peer.length)
    (ir : i+1≤fixed.length+H-(m+1)) :
    entryCurve peer arm fixed d H start v i (m+1)-entryCurve peer arm fixed d H start v i m≤
    entryCurve peer arm fixed d H start v (i+1) (m+1)-entryCurve peer arm fixed d H start v (i+1) m := by
  let g := H-(m+1)
  have g1 : g+1=H-m := by dsimp [g]; omega
  have pl := prefixStock_length peer d g fixed (by dsimp [g]; omega)
  have pp := prefix_rank_adj peer d g i fixed (by dsimp [g]; omega) (by dsimp [g] at pl ⊢; omega)
  rw [g1] at pp
  dsimp [g] at pp
  unfold entryCurve
  change _≤_
  omega

#print axioms curve_convex_adj
#print axioms curve_rank_adj
theorem actual_stock_perm (xs : List Int) (d m : Nat) (fixed : List Nat) :
    (prefixStock xs d fixed m).Perm (fixed++((signedTake xs m).2.map (·+d))) := by
  unfold prefixStock signedTake
  simp only
  have p := ((nearest_perm id ((xs.take m).map Int.natAbs)).map (·+d)).symm
  simp only [List.map_map,Function.comp_def] at p
  simpa [Nat.add_comm,ordered] using p.append_left fixed

theorem prefix_code_price (xs : List Int) (d m i : Nat) (fixed : List Nat)
    (cap : i≤(prefixStock xs d fixed m).length) :
    prefixCost xs d fixed m i=
      ((signedTake xs m).1:Int)+bill (fixed++((signedTake xs m).2.map (·+d))) i := by
  unfold prefixCost
  have p := actual_stock_perm xs d m fixed
  rw [bill_perm p i (by rw [←p.length_eq]; exact cap)]
  rfl

theorem curve_code_price (peer arm : List Int) (fixed : List Nat) (d H start v i m : Nat)
    (ml : 1≤m) (mh : m≤H) (pc : H-m≤peer.length) (ac : m-1≤arm.length)
    (ir : i≤fixed.length+H-m) (vr : v≤m) :
    entryCurve peer arm fixed d H start v i m =
    (signedTake peer (H-m)).1+(signedTake arm (m-1)).1+
    absI ((m:Int)-start) +
    bill (fixed++((signedTake peer (H-m)).2.map (·+d))) i+
    bill ((d+1)::((signedTake arm (m-1)).2.map (·+(d+1)))) v := by
  have p := prefixStock_length peer d (H-m) fixed pc
  have a := prefixStock_length arm (d+1) (m-1) [d+1] ac
  unfold entryCurve
  rw [prefix_code_price _ _ _ _ _ (by omega),prefix_code_price _ _ _ _ _ (by simp at a; omega)]
  simp
  omega

#print axioms actual_stock_perm
#print axioms prefix_code_price
#print axioms curve_code_price
def preparedBins (peer arm : List Int) (fixed : List Nat) (H m : Nat) : Bins :=
   ⟨(signedTake peer (H-m)).2,fixed,1::((signedTake arm (m-1)).2.map (·+1))⟩

theorem curve_matches_long (peer arm : List Int) (fixed : List Nat) (d H start v i m walk : Nat)
    (ml : 1≤m) (mh : m≤H) (pc : H-m≤peer.length) (ac : m-1≤arm.length)
    (ir : i≤fixed.length+H-m) (vr : v≤m) (vp : 0<v) :
    let b := preparedBins peer arm fixed H m
    let base := (signedTake peer (H-m)).1+(signedTake arm (m-1)).1+((m:Int)-start).natAbs+walk
    codeBase b (d+1) base Pay.NONE Pay.NONE i+
       codeLockFee b (d+1) Pay.NONE Pay.NONE (d+1+v) =
    entryCurve peer arm fixed d H start v i m+walk+
      ((d+1)*(d+2)/2:Nat)+i+v := by
  have e := curve_code_price peer arm fixed d H start v i m ml mh pc ac ir vr
  dsimp only
  simp only [codeBase,codeLockFee,lockLen,codeLockedTail,codeImmediate,paidRest,
    preparedBins,payCounts,Pay.hit,Pay.NONE,prepU,prepS,immediateReleases,payFront,
    Bins.after,Bins.shifted,Bins.prefixSum]
  simp [List.map_map,Function.comp_def, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  -- Immediate pool order differs only by permutation.
  have p : (((signedTake peer (H-m)).2.map (·+d))++fixed).Perm
      (fixed++((signedTake peer (H-m)).2.map (·+d))) := List.perm_append_comm
  have pl := prefixStock_length peer d (H-m) fixed pc
  have q := actual_stock_perm peer d (H-m) fixed
  have len : i≤(fixed++((signedTake peer (H-m)).2.map (·+d))).length := by
    rw [←q.length_eq,pl]
    omega
  have eq := bill_perm p i len
  have a := signed_abs ((m:Int)-start)
  have z : v≠0 := by omega
  simp [z]
  have w : d+(v+1)-(d+1)=v := by omega
  rw [w]
  have comm : List.map (fun x:Nat=>d+x) (signedTake peer (H-m)).2 =
      List.map (·+d) (signedTake peer (H-m)).2 := by
    apply List.map_congr_left
    intro x _
    omega
  have ya : List.map (fun x:Nat=>d+(x+1)) (signedTake arm (m-1)).2 =
      List.map (·+(d+1)) (signedTake arm (m-1)).2 := by
    apply List.map_congr_left
    intro x _
    omega
  rw [comm,ya,eq]
  omega

#print axioms curve_matches_long
theorem initial_no_need_dom (a l b : Nat) (need : Bool) :
    Dom (initial ⟨a,l,-(b:Int),false⟩) (initial ⟨a,l,-(b:Int),need⟩) := by
  rw [code_initial,code_initial]
  simp [Dom,net,probeFlag]
  repeat' first | omega | split

theorem initial_valid (a l b : Nat) (need : Bool) : Valid (initial ⟨a,l,-(b:Int),need⟩) := by
  rw [code_initial]
  simp [Valid]
  omega

theorem omit_need_same {a l b : Nat} {rs : List Scan.Layer} {n : Int} {need : Bool}
    (g : GreedyRun (initial ⟨a,l,-(b:Int),need⟩) rs n) :
    ∃ m≤n, GreedyRun (initial ⟨a,l,-(b:Int),false⟩) rs m :=
  greedy_complete (greedy_sound g) (initial_valid _ _ _ _) (initial_no_need_dom _ _ _ _)

#print axioms initial_no_need_dom
#print axioms initial_valid
#print axioms omit_need_same
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

theorem unchanged_probe_offer {T : RootedTree} {s y : Nat} {A : Holes}
    (vy : T.valid y) (f : ForkAt T s y) (cy : Child T.par T.root s y)
    (good : 1≤volume T A (limb T s y))
    {r z : Pay} (ok : allowed T y 1 r z) {a l : Nat}
    (adm : admissible (forkDepths T A y s 1 (volume T A (limb T s y))
      (volume T A (siblings T s y))) 1 r z a l) :
    let m := volume T A (limb T s y)
    let g := volume T A (siblings T s y)
    let v := forkDepths T A y s 1 m g
    let base := adjustPrice T A s y m g+2
    ArithmeticOffer T s A ⟨a,l,-(payFront r z:Int),false⟩
      (entryPrice v 1 base r z a l) ∧
    entryPrice v 1 base r z a l+2=entryPrice v 1 (forkPrice T A s y m g+4) r z a l := by
  dsimp only
  refine ⟨Or.inr ⟨y,1,_,_,_,r,z,.child vy f cy good,ok,rfl,adm,rfl⟩,?_⟩
  simp [entryPrice,forkPrice,P2775Temporal.net]
  omega

theorem m_bounds (y0 fg blocked sizeG sizeY m : Nat) :
    (1≤m ∧ m≤sizeY ∧ 0≤(y0:Int)+fg-blocked-m ∧
      (y0:Int)+fg-blocked-m≤sizeG) ↔
      max 1 ((y0+fg)-blocked-sizeG)≤m ∧ m≤min ((y0+fg)-blocked) sizeY := by
  omega

#print axioms unchanged_probe_offer
#print axioms m_bounds
end P2775Temporal.AFBridge
