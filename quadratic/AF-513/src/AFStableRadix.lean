import AFFullCharge
namespace P2775Temporal.AFBridge

def lessCount {α : Type} (key : α→Int) (xs : List α) (k : Int) :=
  xs.countP (fun x=>decide (key x<k))

def equalCount {α : Type} (key : α→Int) (xs : List α) (k : Int) :=
  xs.countP (fun x=>decide (key x=k))

theorem count_take_mono {α : Type} (p : α→Bool) (xs : List α) {i j : Nat} (ij : i≤j) :
    (xs.take i).countP p≤(xs.take j).countP p := by
  induction xs generalizing i j with
  | nil=>simp
  | cons a xs ih =>
    cases i with
    | zero=>simp
    | succ i=>
      cases j with
      | zero=>omega
      | succ j=>
        simp only [List.take_succ_cons,List.countP_cons]
        have e:=ih (show i≤j by omega)
        omega

theorem count_take_total {α : Type} (p : α→Bool) (xs : List α) (i : Nat) :
    (xs.take i).countP p≤xs.countP p := by
  have q:=count_take_mono p xs (show i≤max i xs.length by omega)
  rwa [List.take_of_length_le (by omega : xs.length≤max i xs.length)] at q

theorem count_group_bound {α : Type} (key : α→Int) (xs : List α) (k : Int) :
    lessCount key xs k+equalCount key xs k≤xs.length := by
  induction xs with
  | nil=>simp [lessCount,equalCount]
  | cons a xs ih=>
    unfold lessCount equalCount at *
    simp only [List.countP_cons,List.length_cons,decide_eq_true_eq]
    split <;> split <;> omega

theorem count_order_bound {α : Type} (key : α→Int) (xs : List α) (a b : Int) (ab : a<b) :
    lessCount key xs a+equalCount key xs a≤lessCount key xs b := by
  induction xs with
  | nil=>simp [lessCount,equalCount]
  | cons x xs ih =>
    unfold lessCount equalCount at *
    simp only [List.countP_cons,decide_eq_true_eq]
    split <;> split <;> split <;> omega

theorem equal_prefix_next {α : Type} (key : α→Int) (xs : List α) (i : Nat)
    (x : α) (h : xs[i]?=some x) :
    equalCount key (xs.take (i+1)) (key x)=equalCount key (xs.take i) (key x)+1 := by
  rw [List.take_succ,h]
  unfold equalCount
  simp [List.countP_append]

theorem rank_group_upper {α : Type} (key : α→Int) (xs : List α) (i : Nat)
    (x : α) (h : xs[i]?=some x) :
    equalCount key (xs.take i) (key x)<equalCount key xs (key x) := by
  have q:=count_take_total (fun x'=>decide (key x'=key x)) xs (i+1)
  change equalCount key (xs.take (i+1)) (key x)≤equalCount key xs (key x) at q
  rw [equal_prefix_next key xs i x h] at q
  omega

def rankPosition {α : Type} (key : α→Int) (xs : List α) (i : Nat) (x : α) :=
  lessCount key xs (key x)+equalCount key (xs.take i) (key x)

theorem rank_position_bound {α : Type} (key : α→Int) (xs : List α) (i : Nat)
    (x : α) (h : xs[i]?=some x) : rankPosition key xs i x<xs.length := by
  have e:=rank_group_upper key xs i x h
  have f:=count_group_bound key xs (key x)
  unfold rankPosition
  omega

theorem rank_position_key {α : Type} (key : α→Int) (xs : List α) (i j : Nat)
    (x y : α) (hi : xs[i]?=some x) (lt : key x<key y) :
    rankPosition key xs i x<rankPosition key xs j y := by
  have e:=rank_group_upper key xs i x hi
  have f:=count_order_bound key xs (key x) (key y) lt
  unfold rankPosition
  omega

theorem rank_position_same {α : Type} (key : α→Int) (xs : List α) (i j : Nat)
    (x y : α) (hi : xs[i]?=some x) (lt : i<j) (eq : key x=key y) :
    rankPosition key xs i x<rankPosition key xs j y := by
  have e:=equal_prefix_next key xs i x hi
  have q:=count_take_mono (fun z=>decide (key z=key x)) xs (show i+1≤j by omega)
  change equalCount key (xs.take (i+1)) (key x)≤equalCount key (xs.take j) (key x) at q
  unfold rankPosition
  rw [←eq]
  omega

theorem rank_position_unique {α : Type} (key : α→Int) (xs : List α) (i j : Nat)
    (x y : α) (hi : xs[i]?=some x) (hj : xs[j]?=some y)
    (ne : i≠j) : rankPosition key xs i x≠rankPosition key xs j y := by
  rcases Int.lt_trichotomy (key x) (key y) with h|h|h
  · exact Nat.ne_of_lt (rank_position_key key xs i j x y hi h)
  · rcases Nat.lt_or_gt_of_ne ne with e|e
    · exact Nat.ne_of_lt (rank_position_same key xs i j x y hi e h)
    · exact Ne.symm (Nat.ne_of_lt (rank_position_same key xs j i y x hj e h.symm))
  · exact Ne.symm (Nat.ne_of_lt (rank_position_key key xs j i y x hj h))

def indexRank {α : Type} (key : α→Int) (xs : List α) (i : Nat) :=
  match xs[i]? with
  | none=>0
  | some x=>rankPosition key xs i x

theorem index_rank_bound {α : Type} (key : α→Int) (xs : List α) (i : Nat)
    (h : i<xs.length) : indexRank key xs i<xs.length := by
  unfold indexRank
  rw [List.getElem?_eq_getElem h]
  exact rank_position_bound key xs i xs[i] (List.getElem?_eq_getElem h)

theorem index_rank_unique {α : Type} (key : α→Int) (xs : List α) (i j : Nat)
    (hi : i<xs.length) (hj : j<xs.length) (ne:i≠j) :
    indexRank key xs i≠indexRank key xs j := by
  unfold indexRank
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
  exact rank_position_unique key xs i j xs[i] xs[j] (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) ne

theorem index_ranks_nodup {α : Type} (key : α→Int) (xs : List α) :
    ((List.range xs.length).map (indexRank key xs)).Nodup := by
  have e (is : List Nat) (nd : is.Nodup) (cap : ∀ i∈is,i<xs.length) :
      (is.map (indexRank key xs)).Nodup := by
    induction is with
    | nil=>simp
    | cons i is ih=>
      obtain ⟨notmem,tail⟩:=List.nodup_cons.mp nd
      simp only [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih tail (fun j m=>cap j (by simp [m]))⟩
      intro m
      obtain ⟨j,jm,eq⟩:=List.mem_map.mp m
      have ne:j≠i := by intro e; subst j; contradiction
      exact index_rank_unique key xs j i (cap j (by simp [jm])) (cap i (by simp)) ne eq
  exact e _ List.nodup_range (fun i m=>List.mem_range.mp m)

theorem index_rank_cover {α : Type} (key : α→Int) (xs : List α) (j : Nat) (h : j<xs.length) :
    ∃ i<xs.length,indexRank key xs i=j := by
  let ranks:=(List.range xs.length).map (indexRank key xs)
  by_cases mem:j∈ranks
  · obtain ⟨i,m,e⟩:=List.mem_map.mp mem
    exact ⟨i,List.mem_range.mp m,e⟩
  · exfalso
    have nd:(j::ranks).Nodup := List.nodup_cons.mpr ⟨mem,index_ranks_nodup key xs⟩
    have sub : ∀ x∈j::ranks,x∈List.range xs.length := by
      intro x m
      rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_range.mpr h
      · obtain ⟨i,m,e⟩:=List.mem_map.mp m
        rw [←e]
        exact List.mem_range.mpr (index_rank_bound key xs i (List.mem_range.mp m))
    have e:=nodup_subset_le (j::ranks) (List.range xs.length) nd sub
    simp [ranks] at e
    omega

#print axioms count_take_mono
#print axioms count_take_total
#print axioms count_group_bound
#print axioms count_order_bound
#print axioms equal_prefix_next
#print axioms rank_group_upper
#print axioms rank_position_bound
#print axioms rank_position_key
#print axioms rank_position_same
#print axioms rank_position_unique
#print axioms index_rank_bound
#print axioms index_rank_unique
#print axioms index_ranks_nodup
#print axioms index_rank_cover

structure RadixState (α : Type) where
  ptr : Int→Nat
  out : Array (Option α)

def radixStep {α : Type} (key : α→Int) (st : RadixState α) (x : α) : RadixState α :=
  let pos:=st.ptr (key x)
  ⟨fun k=>if k=key x then st.ptr k+1 else st.ptr k,
   st.out.setIfInBounds pos (some x)⟩

def radixStart {α : Type} (key : α→Int) (xs : List α) : RadixState α :=
  ⟨lessCount key xs,Array.replicate xs.length none⟩

def radixAt {α : Type} (key : α→Int) (xs : List α) (i : Nat) :=
  (xs.take i).foldl (radixStep key) (radixStart key xs)

theorem radix_fold_ptr {α : Type} (key : α→Int) (xs : List α) (st : RadixState α) (k : Int) :
    (xs.foldl (radixStep key) st).ptr k=st.ptr k+equalCount key xs k := by
  induction xs generalizing st with
  | nil=>simp [equalCount]
  | cons x xs ih=>
    rw [List.foldl_cons,ih]
    unfold radixStep equalCount
    dsimp only
    simp only [List.countP_cons,decide_eq_true_eq]
    by_cases e:k=key x
    · simp [e]; omega
    · have ne:key x≠k:=Ne.symm e
      simp [e,ne]

theorem radix_at_ptr {α : Type} (key : α→Int) (xs : List α) (i : Nat) (k : Int) :
    (radixAt key xs i).ptr k=lessCount key xs k+equalCount key (xs.take i) k :=
  radix_fold_ptr key _ _ _

theorem radix_fold_size {α : Type} (key : α→Int) (xs : List α) (st : RadixState α) :
    (xs.foldl (radixStep key) st).out.size=st.out.size := by
  induction xs generalizing st with
  | nil=>rfl
  | cons x xs ih=>
    rw [List.foldl_cons,ih]
    simp [radixStep,Array.size_setIfInBounds]

theorem radix_at_size {α : Type} (key : α→Int) (xs : List α) (i : Nat) :
    (radixAt key xs i).out.size=xs.length := by
  unfold radixAt
  rw [radix_fold_size]
  simp [radixStart]

theorem radix_at_succ {α : Type} (key : α→Int) (xs : List α) (i : Nat) (x : α)
    (h : xs[i]?=some x) :
    radixAt key xs (i+1)=radixStep key (radixAt key xs i) x := by
  unfold radixAt
  rw [List.take_succ,h]
  simp [List.foldl_append]

theorem radix_at_write {α : Type} (key : α→Int) (xs : List α) (j i : Nat)
    (x : α) (hi : xs[i]?=some x) (ij : i<j) (jn : j≤xs.length) :
    (radixAt key xs j).out[rankPosition key xs i x]?=some (some x) := by
  induction j with
  | zero=>omega
  | succ j ih=>
    have hj:j<xs.length := by omega
    let y:=xs[j]
    have hy:xs[j]?=some y := List.getElem?_eq_getElem hj
    rw [radix_at_succ key xs j y hy]
    unfold radixStep
    dsimp only
    rw [radix_at_ptr]
    change ((radixAt key xs j).out.setIfInBounds (rankPosition key xs j y) (some y))[rankPosition key xs i x]?=_
    rw [Array.getElem?_setIfInBounds]
    by_cases eq : i=j
    · subst i
      rw [hi] at hy
      have e:=Option.some.inj hy
      rw [e,if_pos rfl,radix_at_size]
      rw [if_pos (rank_position_bound key xs j y (by simpa [e] using hi))]
    · have ne:=rank_position_unique key xs j i y x hy hi (Ne.symm eq)
      rw [if_neg ne]
      exact ih (by omega) (by omega)

def radixOut {α : Type} (key : α→Int) (xs : List α) :=
  (radixAt key xs xs.length).out

def stableRadix {α : Type} (key : α→Int) (xs : List α) : List α :=
  (radixOut key xs).toList.filterMap id

theorem radix_out_complete {α : Type} (key : α→Int) (xs : List α) (j : Nat)
    (h : j<xs.length) : ∃ x,(radixOut key xs)[j]?=some (some x) := by
  obtain ⟨i,hi,e⟩:=index_rank_cover key xs j h
  let x:=xs[i]
  have hx:xs[i]?=some x := List.getElem?_eq_getElem hi
  unfold indexRank at e
  rw [hx] at e
  change rankPosition key xs i x=j at e
  obtain t:=radix_at_write key xs xs.length i x hx hi (Nat.le_refl _)
  rw [e] at t
  exact ⟨x,t⟩

theorem options_all_some {α : Type} (xs : List (Option α))
    (h : ∀ i<xs.length,∃ x,xs[i]?=some (some x)) :
    xs=(xs.filterMap id).map some := by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    obtain ⟨a,e⟩:=h 0 (by simp)
    simp at e
    subst x
    have p:∀ i<xs.length,∃ x,xs[i]?=some (some x) := by
      intro i m
      obtain ⟨b,hb⟩:=h (i+1) (by simp; omega)
      exact ⟨b,by simpa using hb⟩
    have q:=ih p
    change some a::xs=some a::((xs.filterMap id).map some)
    exact congrArg (List.cons (some a)) q

theorem radix_out_list {α : Type} (key : α→Int) (xs : List α) :
    (radixOut key xs).toList=(stableRadix key xs).map some := by
  apply options_all_some
  intro j h
  rw [Array.length_toList,show (radixOut key xs).size=xs.length from radix_at_size _ _ _] at h
  rw [Array.getElem?_toList]
  exact radix_out_complete key xs j h

theorem stable_radix_length {α : Type} (key : α→Int) (xs : List α) :
    (stableRadix key xs).length=xs.length := by
  have e:=congrArg List.length (radix_out_list key xs)
  rw [Array.length_toList,List.length_map] at e
  rw [←e]
  exact radix_at_size key xs xs.length

theorem stable_radix_rank {α : Type} (key : α→Int) (xs : List α) (i : Nat)
    (x : α) (h : xs[i]?=some x) :
    (stableRadix key xs)[rankPosition key xs i x]?=some x := by
  have hi: i<xs.length := (List.getElem?_eq_some_iff.mp h).choose
  have e:=radix_at_write key xs xs.length i x h hi (Nat.le_refl _)
  change (radixOut key xs)[rankPosition key xs i x]?=some (some x) at e
  rw [←Array.getElem?_toList,radix_out_list,List.getElem?_map] at e
  cases q:(stableRadix key xs)[rankPosition key xs i x]? with
  | none=>simp [q] at e
  | some z=>simp [q] at e; simpa [e]

theorem stable_radix_source {α : Type} (key : α→Int) (xs : List α) (j : Nat)
    (x : α) (h : (stableRadix key xs)[j]?=some x) :
    ∃ i<xs.length,xs[i]?=some x ∧ rankPosition key xs i x=j := by
  have jlen:j<(stableRadix key xs).length := (List.getElem?_eq_some_iff.mp h).choose
  rw [stable_radix_length] at jlen
  obtain ⟨i,hi,e⟩:=index_rank_cover key xs j jlen
  let y:=xs[i]
  have hy:xs[i]?=some y := List.getElem?_eq_getElem hi
  unfold indexRank at e
  rw [hy] at e
  change rankPosition key xs i y=j at e
  have t:=stable_radix_rank key xs i y hy
  rw [e,h] at t
  have eq:=Option.some.inj t
  exact ⟨i,hi,by simpa [eq] using hy,by simpa [eq] using e⟩

theorem stable_radix_sorted {α : Type} (key : α→Int) (xs : List α) :
    (stableRadix key xs).Pairwise (fun x y=>key x≤key y) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  let x:=(stableRadix key xs)[i]
  let y:=(stableRadix key xs)[j]
  obtain ⟨a,ah,ax,ae⟩:=stable_radix_source key xs i x (List.getElem?_eq_getElem hi)
  obtain ⟨b,bh,bx,be⟩:=stable_radix_source key xs j y (List.getElem?_eq_getElem hj)
  change key x≤key y
  by_cases le:key x≤key y
  · exact le
  · have e:=rank_position_key key xs b a y x bx (by omega)
    omega

theorem stable_radix_same_order {α : Type} (key : α→Int) (xs : List α) (i j : Nat)
    (x y : α) (hi : xs[i]?=some x) (hj : xs[j]?=some y)
    (eq : key x=key y) :
    (rankPosition key xs i x<rankPosition key xs j y ↔ i<j) := by
  constructor
  · intro h
    by_cases ij:i<j
    · exact ij
    · by_cases same:i=j
      · subst j
        rw [hi] at hj
        have e:=Option.some.inj hj
        rw [e] at h
        omega
      · have r:=rank_position_same key xs j i y x hj (by omega) eq.symm
        omega
  · intro e
    exact rank_position_same key xs i j x y hi e eq

theorem stable_radix_member {α : Type} (key : α→Int) (xs : List α) (x : α) :
    x∈stableRadix key xs ↔ x∈xs := by
  constructor
  · intro m
    obtain ⟨j,h,e⟩:=List.mem_iff_getElem.mp m
    have jx: (stableRadix key xs)[j]?=some x := by rw [List.getElem?_eq_getElem h,e]
    obtain ⟨i,hi,eq,_⟩:=stable_radix_source key xs j x jx
    obtain ⟨_,r⟩:=List.getElem?_eq_some_iff.mp eq
    exact List.mem_iff_getElem.mpr ⟨i,hi,r⟩
  · intro m
    obtain ⟨i,h,e⟩:=List.mem_iff_getElem.mp m
    have ix:xs[i]?=some x := by rw [List.getElem?_eq_getElem h,e]
    have q:=stable_radix_rank key xs i x ix
    obtain ⟨j,r⟩:=List.getElem?_eq_some_iff.mp q
    exact List.mem_iff_getElem.mpr ⟨_,j,r⟩

#print axioms radix_fold_ptr
#print axioms radix_at_ptr
#print axioms radix_fold_size
#print axioms radix_at_size
#print axioms radix_at_succ
#print axioms radix_at_write
#print axioms radix_out_complete
#print axioms options_all_some
#print axioms radix_out_list
#print axioms stable_radix_length
#print axioms stable_radix_rank
#print axioms stable_radix_source
#print axioms stable_radix_sorted
#print axioms stable_radix_same_order
#print axioms stable_radix_member

theorem histogram_key_count {α : Type} (key : α→Int) (xs : List α) (lo : Int) (width j : Nat)
    (low : ∀ x∈xs,lo≤key x) (hj:j<width) :
    histRead (histogram lo width (xs.map key)) j=equalCount key xs (bucketValue lo j) := by
  rw [histogram_read _ _ _ _ hj,List.countP_map]
  unfold equalCount
  apply List.countP_congr
  intro x xm
  simp only [Function.comp_apply,decide_eq_true_eq]
  constructor
  · intro e
    rw [←bucket_inverse (low x xm),e]
  · intro e
    rw [e,value_bucket]

theorem bucket_less {lo x : Int} (h : lo≤x) (j : Nat) :
    bucket lo x<j ↔ x<bucketValue lo j := by
  unfold bucket bucketValue; omega

theorem count_prefix_buckets {α : Type} (key : α→Int) (xs : List α) (lo : Int) (j : Nat)
    (low : ∀ x∈xs,lo≤key x) :
    ((List.range j).map fun i=>equalCount key xs (bucketValue lo i)).sum=
      lessCount key xs (bucketValue lo j) := by
  induction xs with
  | nil=>
    unfold equalCount lessCount
    simp
    rw [sum_const]
    simp
  | cons x xs ih =>
    have kl:=low x (by simp)
    have q:=ih (fun y m=>low y (by simp [m]))
    have e : (List.range j).map (fun i=>equalCount key (x::xs) (bucketValue lo i)) =
        (List.range j).map (fun i=>equalCount key xs (bucketValue lo i)+(if i=bucket lo (key x) then 1 else 0)) := by
      apply List.map_congr_left
      intro i _
      unfold equalCount
      simp only [List.countP_cons,decide_eq_true_eq]
      have iff : key x=bucketValue lo i ↔ i=bucket lo (key x) := by
        constructor
        · intro h; rw [h,value_bucket]
        · intro h; rw [h,bucket_inverse kl]
      simp [iff]
    rw [e,map_sum_add,q]
    have indicator : ((List.range j).map (fun i=>if i=bucket lo (key x) then 1 else 0)).sum=
        if bucket lo (key x)<j then 1 else 0 := by
      by_cases lt:bucket lo (key x)<j
      · rw [if_pos lt]
        exact one_credit j (bucket lo (key x)) 1 lt
      · rw [if_neg lt]
        have z : (List.range j).map (fun i=>if i=bucket lo (key x) then 1 else 0)=(List.range j).map (fun _=>0) := by
          apply List.map_congr_left
          intro i m
          have h:=List.mem_range.mp m
          have ne:i≠bucket lo (key x):=by omega
          simp [ne]
        rw [z,sum_const]
        simp
    rw [indicator]
    unfold lessCount
    simp only [List.countP_cons,decide_eq_true_eq]
    simp [bucket_less kl j]

def histPrefix (h : Array Nat) (i : Nat) :=
  ((List.range i).map (histRead h)).sum

theorem hist_prefix_succ (h : Array Nat) (i : Nat) :
    histPrefix h (i+1)=histPrefix h i+histRead h i := by
  unfold histPrefix
  rw [List.range_succ,List.map_append,Scan.Phys.sum_append]
  simp

theorem histogram_prefix_exact {α : Type} (key : α→Int) (xs : List α) (lo : Int) (width j : Nat)
    (low : ∀ x∈xs,lo≤key x) (hj:j≤width) :
    histPrefix (histogram lo width (xs.map key)) j=lessCount key xs (bucketValue lo j) := by
  unfold histPrefix
  have q : (List.range j).map (histRead (histogram lo width (xs.map key)))=
      (List.range j).map (fun i=>equalCount key xs (bucketValue lo i)) := by
    apply List.map_congr_left
    intro i m
    exact histogram_key_count key xs lo width i low (by have e:=List.mem_range.mp m; omega)
  rw [q,count_prefix_buckets key xs lo j low]

structure PrefixState where
  ptr : Array Nat
  sum : Nat

def prefixStep (st : PrefixState) (i : Nat) : PrefixState :=
  ⟨st.ptr.setIfInBounds i st.sum,st.sum+histRead st.ptr i⟩

def prefixAt (h : Array Nat) (i : Nat) :=
  (List.range i).foldl prefixStep ⟨h,0⟩

theorem prefix_at_succ (h : Array Nat) (i : Nat) :
    prefixAt h (i+1)=prefixStep (prefixAt h i) i := by
  unfold prefixAt
  rw [List.range_succ]
  simp [List.foldl_append]

theorem prefix_at_exact (h : Array Nat) (i : Nat) (hi:i≤h.size) :
    let st:=prefixAt h i
    st.ptr.size=h.size ∧ st.sum=histPrefix h i ∧
    ∀ j<h.size,histRead st.ptr j=if j<i then histPrefix h j else histRead h j := by
  induction i with
  | zero => simp [prefixAt,histPrefix]
  | succ i ih=>
    have e:=ih (by omega)
    dsimp only at e
    rw [prefix_at_succ]
    have read:=e.2.2 i (by omega)
    simp at read
    unfold prefixStep
    dsimp only
    refine ⟨by simp [e.1],by rw [e.2.1,read,hist_prefix_succ],?_⟩
    intro j hj
    unfold histRead
    rw [Array.getElem?_setIfInBounds]
    by_cases eq:i=j
    · subst j
      simp [e.1,show i<h.size by omega,e.2.1]
    · have q:=e.2.2 j hj
      have ee : (j<i+1)=(j<i) := by
        apply propext; omega
      simp only [if_neg eq,ee]
      exact q

def finiteRadixPointers {α : Type} (key : α→Int) (xs : List α) (lo : Int) (width : Nat) :=
  (prefixAt (histogram lo width (xs.map key)) width).ptr

theorem finite_ptr_size {α : Type} (key : α→Int) (xs : List α) (lo : Int) (width : Nat) :
    (finiteRadixPointers key xs lo width).size=width := by
  unfold finiteRadixPointers
  have h:=prefix_at_exact (histogram lo width (xs.map key)) width (by simp [histogram_size])
  rw [histogram_size] at h
  exact h.1

theorem finite_ptr_read {α : Type} (key : α→Int) (xs : List α) (lo : Int) (width j : Nat)
    (low:∀ x∈xs,lo≤key x) (hj:j<width) :
    histRead (finiteRadixPointers key xs lo width) j=lessCount key xs (bucketValue lo j) := by
  unfold finiteRadixPointers
  have h:=prefix_at_exact (histogram lo width (xs.map key)) width (by simp [histogram_size])
  have e:=h.2.2 j (by simpa [histogram_size] using hj)
  rw [if_pos hj,histogram_prefix_exact key xs lo width j low (by omega)] at e
  exact e

#print axioms histogram_key_count
#print axioms bucket_less
#print axioms count_prefix_buckets
#print axioms hist_prefix_succ
#print axioms histogram_prefix_exact
#print axioms prefix_at_succ
#print axioms prefix_at_exact
#print axioms finite_ptr_size
#print axioms finite_ptr_read

structure FiniteRadixState (α : Type) where
  ptr : Array Nat
  out : Array (Option α)

def finiteRadixStep {α : Type} (key : α→Int) (lo : Int) (st : FiniteRadixState α) (x : α) :=
  let j:=bucket lo (key x)
  let pos:=histRead st.ptr j
  (⟨histInc st.ptr j,st.out.setIfInBounds pos (some x)⟩ : FiniteRadixState α)

def finiteRadixStart {α : Type} (key : α→Int) (xs : List α) (lo : Int) (width : Nat) :
    FiniteRadixState α :=
  ⟨finiteRadixPointers key xs lo width,Array.replicate xs.length none⟩

def finiteRefines {α : Type} (lo : Int) (width : Nat) (a : FiniteRadixState α) (b : RadixState α) : Prop :=
  a.ptr.size=width ∧ a.out=b.out ∧ ∀ j<width,histRead a.ptr j=b.ptr (bucketValue lo j)

theorem finite_start_refines {α : Type} (key : α→Int) (xs : List α) (lo : Int) (width : Nat)
    (low:∀ x∈xs,lo≤key x) :
    finiteRefines lo width (finiteRadixStart key xs lo width) (radixStart key xs) :=
  ⟨finite_ptr_size key xs lo width,rfl,fun j m=>finite_ptr_read key xs lo width j low m⟩

theorem finite_step_refines {α : Type} (key : α→Int) (lo : Int) (width : Nat)
    (a : FiniteRadixState α) (b : RadixState α) (x : α)
    (rel : finiteRefines lo width a b) (low:lo≤key x) (lim:bucket lo (key x)<width) :
    finiteRefines lo width (finiteRadixStep key lo a x) (radixStep key b x) := by
  obtain ⟨sz,out,ptr⟩:=rel
  have read:=ptr (bucket lo (key x)) lim
  rw [bucket_inverse low] at read
  unfold finiteRefines finiteRadixStep radixStep
  dsimp only
  refine ⟨by rw [hist_inc_size,sz],by rw [out,read],?_⟩
  intro j hj
  rw [hist_inc_read a.ptr _ j (by omega),ptr j hj]
  have eq : bucket lo (key x)=j ↔ bucketValue lo j=key x := by
    constructor
    · intro e; rw [←e,bucket_inverse low]
    · intro e; rw [←e,value_bucket]
  by_cases e:bucket lo (key x)=j
  · simp [e,eq.mp e]
  · have ne:bucketValue lo j≠key x:=fun h=>e (eq.mpr h)
    simp [e,ne]

theorem finite_fold_refines {α : Type} (key : α→Int) (lo : Int) (width : Nat)
    (xs : List α) (a : FiniteRadixState α) (b : RadixState α)
    (rel : finiteRefines lo width a b)
    (range:∀ x∈xs,lo≤key x ∧ bucket lo (key x)<width) :
    finiteRefines lo width (xs.foldl (finiteRadixStep key lo) a)
      (xs.foldl (radixStep key) b) := by
  induction xs generalizing a b with
  | nil=>exact rel
  | cons x xs ih=>
    have h:=range x (by simp)
    exact ih _ _ (finite_step_refines _ _ _ _ _ x rel h.1 h.2)
      (fun y m=>range y (by simp [m]))

def finiteRadix {α : Type} (key : α→Int) (xs : List α) (lo : Int) (width : Nat) : List α :=
  ((xs.foldl (finiteRadixStep key lo) (finiteRadixStart key xs lo width)).out.toList).filterMap id

theorem finite_radix_exact {α : Type} (key : α→Int) (xs : List α) (lo : Int) (width : Nat)
    (range : ∀ x∈xs,lo≤key x ∧ bucket lo (key x)<width) :
    finiteRadix key xs lo width=stableRadix key xs := by
  have e:=finite_fold_refines key lo width xs _ _ 
    (finite_start_refines key xs lo width (fun x m=>(range x m).1)) range
  unfold finiteRadix stableRadix radixOut radixAt
  rw [List.take_length]
  rw [e.2.1]

def boundsFold {α : Type} (key : α→Int) (xs : List α) (lo hi : Int) :=
  xs.foldl (fun (l,h) x=>(min l (key x),max h (key x))) (lo,hi)

def actualBounds {α : Type} (key : α→Int) : List α→Int×Int
  | []=>(0,0)
  | x::xs=>boundsFold key xs (key x) (key x)

theorem bounds_fold_range {α : Type} (key : α→Int) (xs : List α) (lo hi : Int) :
    let p:=boundsFold key xs lo hi
    p.1≤lo ∧ hi≤p.2 ∧ ∀ x∈xs,p.1≤key x ∧ key x≤p.2 := by
  induction xs generalizing lo hi with
  | nil=>simp [boundsFold]
  | cons x xs ih=>
    let l:=min lo (key x)
    let h:=max hi (key x)
    have e:=ih l h
    have a:=Int.min_le_left lo (key x)
    have b:=Int.le_max_left hi (key x)
    have c:=Int.min_le_right lo (key x)
    have d:=Int.le_max_right hi (key x)
    change (boundsFold key xs l h).1≤lo ∧ hi≤(boundsFold key xs l h).2 ∧
      ∀ y∈x::xs,(boundsFold key xs l h).1≤key y ∧ key y≤(boundsFold key xs l h).2
    dsimp only at e
    refine ⟨by omega,by omega,?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨by omega,by omega⟩
    · exact e.2.2 y m

theorem actual_bounds_range {α : Type} (key : α→Int) (xs : List α) :
    ∀ x∈xs,(actualBounds key xs).1≤key x ∧ key x≤(actualBounds key xs).2 := by
  cases xs with
  | nil=>simp
  | cons x xs=>
    have e:=bounds_fold_range key xs (key x) (key x)
    dsimp only [actualBounds] at *
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨e.1,e.2.1⟩
    · exact e.2.2 y m

theorem bounds_fold_inside {α : Type} (key : α→Int) (xs : List α) (lo hi L U : Int)
    (hlo:L≤lo) (hhi:hi≤U) (range:∀ x∈xs,L≤key x ∧ key x≤U) :
    L≤(boundsFold key xs lo hi).1 ∧ (boundsFold key xs lo hi).2≤U := by
  induction xs generalizing lo hi with
  | nil=>exact ⟨hlo,hhi⟩
  | cons x xs ih=>
    have e:=range x (by simp)
    exact ih (min lo (key x)) (max hi (key x)) (Int.le_min.mpr ⟨hlo,e.1⟩) (Int.max_le.mpr ⟨hhi,e.2⟩)
      (fun y m=>range y (by simp [m]))

theorem actual_bounds_inside {α : Type} (key : α→Int) (xs : List α)
    (nonempty : xs≠[]) (L U : Int) (range:∀ x∈xs,L≤key x ∧ key x≤U) :
    L≤(actualBounds key xs).1 ∧ (actualBounds key xs).2≤U := by
  cases xs with
  | nil=>contradiction
  | cons x xs=>
    have e:=range x (by simp)
    exact bounds_fold_inside key xs (key x) (key x) L U e.1 e.2 (fun y m=>range y (by simp [m]))

def radixActual {α : Type} (key : α→Int) (xs : List α) : List α :=
  let (lo,hi):=actualBounds key xs
  finiteRadix key xs lo (hi-lo+1).toNat

theorem radix_actual_exact {α : Type} (key : α→Int) (xs : List α) :
    radixActual key xs=stableRadix key xs := by
  change finiteRadix key xs (actualBounds key xs).1 ((actualBounds key xs).2-(actualBounds key xs).1+1).toNat=stableRadix key xs
  apply finite_radix_exact
  intro x m
  have e:=actual_bounds_range key xs x m
  unfold bucket
  omega

theorem radix_actual_width {α : Type} (key : α→Int) (xs : List α)
    (nonempty : xs≠[]) (L U : Int) (range:∀ x∈xs,L≤key x ∧ key x≤U) :
    ((actualBounds key xs).2-(actualBounds key xs).1+1).toNat≤(U-L+1).toNat := by
  have e:=actual_bounds_inside key xs nonempty L U range
  apply Int.toNat_le_toNat
  omega

#print axioms finite_start_refines
#print axioms finite_step_refines
#print axioms finite_fold_refines
#print axioms finite_radix_exact
#print axioms bounds_fold_range
#print axioms actual_bounds_range
#print axioms bounds_fold_inside
#print axioms actual_bounds_inside
#print axioms radix_actual_exact
#print axioms radix_actual_width

end P2775Temporal.AFBridge