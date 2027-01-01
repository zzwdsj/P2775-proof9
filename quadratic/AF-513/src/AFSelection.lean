import AFVirtualReplay
namespace AFSelection
universe u
inductive Mask {α:Type u} : List α→List α→List α→Prop
  | nil:Mask [] [] []
  | selected {x xs a b}:Mask xs a b→Mask (x::xs) (x::a) b
  | retained {x xs a b}:Mask xs a b→Mask (x::xs) a (x::b)

theorem mask_sublist {α:Type u} {xs a b:List α} (h:Mask xs a b) :
    a.Sublist xs ∧ b.Sublist xs := by
  induction h with
  | nil => exact ⟨List.Sublist.slnil,List.Sublist.slnil⟩
  | @selected x xs a b h ih => exact ⟨List.Sublist.cons₂ x ih.1,List.Sublist.cons x ih.2⟩
  | @retained x xs a b h ih => exact ⟨List.Sublist.cons x ih.1,List.Sublist.cons₂ x ih.2⟩

theorem mask_length {α:Type u} {xs a b:List α} (h:Mask xs a b) :
    a.length+b.length=xs.length := by
  induction h <;> simp <;> omega

theorem mask_none {α:Type u} (xs:List α) : Mask xs [] xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .retained ih

theorem mask_all {α:Type u} (xs:List α) : Mask xs xs [] := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .selected ih

theorem mask_append {α:Type u} {xs a b ys c d:List α} (h:Mask xs a b) (g:Mask ys c d) :
    Mask (xs++ys) (a++c) (b++d) := by
  induction h with
  | nil => simpa using g
  | selected h ih => exact .selected ih
  | retained h ih => exact .retained ih

theorem mask_split {α:Type u} {xs ys a b:List α} (h:Mask (xs++ys) a b) :
    ∃ a1 b1 a2 b2, Mask xs a1 b1 ∧ Mask ys a2 b2 ∧ a=a1++a2 ∧ b=b1++b2 := by
  induction xs generalizing a b with
  | nil => exact ⟨[],[],a,b,.nil,h,rfl,rfl⟩
  | cons x xs ih =>
    cases h with
    | selected h =>
      obtain ⟨a1,b1,a2,b2,h1,h2,ha,hb⟩:=ih h
      exact ⟨x::a1,b1,a2,b2,.selected h1,h2,by simp [ha],hb⟩
    | retained h =>
      obtain ⟨a1,b1,a2,b2,h1,h2,ha,hb⟩:=ih h
      exact ⟨a1,x::b1,a2,b2,.retained h1,h2,ha,by simp [hb]⟩

theorem mask_drop_top {α:Type u} (xs:List α) (n:Nat) :
    Mask xs (xs.drop n) (xs.take n) := by
  induction xs generalizing n with
  | nil => simp; exact .nil
  | cons x xs ih =>
    cases n with
    | zero => simp; exact mask_all (x::xs)
    | succ n => exact .retained (ih n)

theorem mask_perm {α:Type u} {xs ys:List α} (h:xs.Perm ys) {a b:List α}
    (m:Mask ys a b) : ∃ a' b', Mask xs a' b' ∧ a'.Perm a ∧ b'.Perm b := by
  induction h generalizing a b with
  | nil => cases m; exact ⟨[],[],.nil,.nil,.nil⟩
  | @cons x xs ys h ih =>
    cases m with
    | selected m =>
      obtain ⟨a',b',m',pa,pb⟩:=ih m
      exact ⟨x::a',b',.selected m',.cons x pa,pb⟩
    | retained m =>
      obtain ⟨a',b',m',pa,pb⟩:=ih m
      exact ⟨a',x::b',.retained m',pa,.cons x pb⟩
  | @swap x y xs =>
    cases m with
    | selected m =>
      cases m with
      | selected m => exact ⟨_,_,.selected (.selected m),.swap _ _ _,.refl _⟩
      | retained m => exact ⟨_,_,.retained (.selected m),.refl _,.refl _⟩
    | retained m =>
      cases m with
      | selected m => exact ⟨_,_,.selected (.retained m),.refl _,.refl _⟩
      | retained m => exact ⟨_,_,.retained (.retained m),.refl _,.swap _ _ _⟩
  | @trans xs ys zs h1 h2 ih1 ih2 =>
    obtain ⟨a1,b1,m1,pa,pb⟩:=ih2 m
    obtain ⟨a2,b2,m2,pa',pb'⟩:=ih1 m1
    exact ⟨a2,b2,m2,pa'.trans pa,pb'.trans pb⟩

theorem perm_move_head {α:Type u} (x:α) (a b:List α) :
    (x::(a++b)).Perm (a++x::b) := by
  induction a with
  | nil=>exact .refl _
  | cons y a ih => exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ ih)

theorem mask_perm_part {α:Type u} {xs a b:List α} (h:Mask xs a b) :
    xs.Perm (a++b) := by
  induction h with
  | nil => exact .nil
  | selected h ih => exact .cons _ ih
  | @retained x xs a b h ih =>
    exact (List.Perm.cons _ ih).trans (perm_move_head x a b)

theorem mask_sum {xs a b:List Int} (h:Mask xs a b) : xs.sum=a.sum+b.sum := by
  induction h <;> simp [List.sum_cons] <;> omega
def sortInt (xs:List Int):List Int := xs.mergeSort (fun a b=>decide (a≤b))
theorem sortInt_perm (xs:List Int) : (sortInt xs).Perm xs := List.mergeSort_perm _ _
theorem sortInt_sorted (xs:List Int) : (sortInt xs).Pairwise (·≤·) := by
  have h := List.sorted_mergeSort (le:=fun (a b:Int)=>decide (a≤b))
    (by intro a b c h1 h2; simp at h1 h2 ⊢; omega)
    (by intro a b; simp; omega) xs
  simpa [sortInt] using h

theorem perm_sum {xs ys:List Int} (h:xs.Perm ys) : xs.sum=ys.sum := by
  induction h <;> simp [List.sum_cons] <;> omega

theorem sortInt_sublist {xs ys:List Int} (h:xs.Sublist ys) : (sortInt xs).Sublist (sortInt ys) := by
  obtain ⟨zs,hp⟩:=h.exists_perm_append
  have hh:sortInt ys=AFProject.sortedMerge (sortInt xs) (sortInt zs):=by
    apply List.Perm.eq_of_sorted (fun a b _ _ h1 h2=>Int.le_antisymm h1 h2)
    · exact sortInt_sorted _
    · exact AFProject.sortedMerge_order _ _ (sortInt_sorted _) (sortInt_sorted _)
    · exact (((sortInt_perm ys).trans hp).trans
        (((sortInt_perm xs).append (sortInt_perm zs)).symm)).trans (AFProject.sortedMerge_perm _ _).symm
  rw [hh]
  exact AFProject.old_sublist_merge _ _

theorem select_largest (xs:List Int) (j:Nat) (hj:j≤xs.length) :
    ∃ sel rem, Mask xs sel rem ∧ sel.length=j ∧
    sel.sum=AFProject.pref (sortInt xs) xs.length-AFProject.pref (sortInt xs) (xs.length-j) := by
  have h:=mask_drop_top (sortInt xs) (xs.length-j)
  obtain ⟨sel,rem,hm,ha,hb⟩:=mask_perm (sortInt_perm xs).symm h
  refine ⟨sel,rem,hm,?_,?_⟩
  · have h1:=ha.length_eq
    have h2: (sortInt xs).length=xs.length:=(sortInt_perm xs).length_eq
    simp only [List.length_drop,h2] at h1
    omega
  · have h1:=perm_sum ha
    have h2:=mask_sum h
    unfold AFProject.pref
    rw [show xs.length=(sortInt xs).length by exact (sortInt_perm xs).length_eq.symm, List.take_length]
    have h3:(sortInt xs).length=xs.length:=(sortInt_perm xs).length_eq
    rw [h3]
    omega

inductive Within {α:Type u} : Nat→List α→List α→List α→Prop
  | nil (v:Nat):Within v [] [] []
  | selected {v x xs a b}:Within v xs a b→Within (v+1) (x::xs) (x::a) b
  | retained {v x xs a b}:Within (v-1) xs a b→Within v (x::xs) a (x::b)

theorem within_mask {α:Type u} {v:Nat} {xs a b:List α}(h:Within v xs a b):Mask xs a b := by
  induction h with
  | nil _=>exact .nil
  | selected _ ih=>exact .selected ih
  | retained _ ih=>exact .retained ih

theorem within_count {α:Type u} {v:Nat} {xs a b:List α}(h:Within v xs a b):a.length≤v := by
  induction h <;> simp only [List.length_nil,List.length_cons] at * <;> omega

theorem within_none {α:Type u} (v:Nat) (xs:List α):Within v xs [] xs := by
  induction xs generalizing v with
  | nil=>exact .nil _
  | cons x xs ih=>exact .retained (ih _)

theorem within_take {α:Type u} {xs a b:List α} {v:Nat}
    (h:Mask (xs.take v) a b):Within v xs a (b++xs.drop v) := by
  induction xs generalizing v a b with
  | nil=>simp at h;cases h; simpa using (Within.nil (α:=α) v)
  | cons x xs ih =>
    cases v with
    | zero =>
      simp at h
      cases h
      simpa using within_none 0 (x::xs)
    | succ v =>
      simp only [List.take_succ_cons] at h
      cases h with
      | selected h => exact .selected (ih h)
      | retained h => exact .retained (ih h)

theorem within_split {α:Type u} {v:Nat} {xs ys a b:List α}
    (h:Within v (xs++ys) a b) :
    ∃ a1 b1 a2 b2, Mask xs a1 b1 ∧ Within (v-xs.length) ys a2 b2 ∧
      a=a1++a2 ∧ b=b1++b2 := by
  induction xs generalizing v a b with
  | nil=>exact ⟨[],[],a,b,.nil,by simpa using h,rfl,rfl⟩
  | cons x xs ih =>
    cases h with
    | @selected v x' rest sa sb h =>
      obtain ⟨a1,b1,a2,b2,h1,h2,ha,hb⟩:=ih h
      refine ⟨x::a1,b1,a2,b2,.selected h1,?_,by simp [ha],hb⟩
      simpa using h2
    | @retained v x' rest sa sb h =>
      obtain ⟨a1,b1,a2,b2,h1,h2,ha,hb⟩:=ih h
      refine ⟨a1,x::b1,a2,b2,.retained h1,?_,ha,by simp [hb]⟩
      simpa [Nat.sub_sub,Nat.add_comm] using h2

def sortBy {α:Type u} (price:α→Int) (xs:List α):List α :=
  xs.mergeSort (fun a b=>decide (price a≤price b))

theorem sortBy_perm {α:Type u} (price:α→Int) (xs:List α):(sortBy price xs).Perm xs :=
  List.mergeSort_perm _ _

theorem sortBy_map {α:Type u} (price:α→Int) (xs:List α):
    (sortBy price xs).map price=sortInt (xs.map price) := by
  apply List.Perm.eq_of_sorted (fun a b _ _ h1 h2=>Int.le_antisymm h1 h2)
  · have h := List.sorted_mergeSort (le:=fun a b=>decide (price a≤price b))
      (by intro a b c h1 h2; simp at h1 h2 ⊢; omega)
      (by intro a b; simp; omega) xs
    have h':(sortBy price xs).Pairwise (fun a b=>price a≤price b):=by simpa [sortBy] using h
    exact List.Pairwise.map price (fun _ _ hab=>hab) h'
  · exact sortInt_sorted _
  · exact ((sortBy_perm price xs).map price).trans (sortInt_perm _).symm

theorem mask_map {α:Type u} {β:Type} (f:α→β) {xs a b:List α} (h:Mask xs a b):
    Mask (xs.map f) (a.map f) (b.map f) := by
  induction h with
  | nil=>exact .nil
  | selected _ ih=>exact .selected ih
  | retained _ ih=>exact .retained ih

theorem select_largest_by {α:Type u} (price:α→Int) (xs:List α) (j:Nat) (hj:j≤xs.length):
    ∃ sel rem, Mask xs sel rem ∧ sel.length=j ∧
    (sel.map price).sum=AFProject.pref (sortInt (xs.map price)) xs.length-
      AFProject.pref (sortInt (xs.map price)) (xs.length-j) := by
  let sorted:=sortBy price xs
  have hp:sorted.Perm xs:=sortBy_perm price xs
  have h:=mask_drop_top sorted (xs.length-j)
  obtain ⟨sel,rem,hm,ha,hb⟩:=mask_perm hp.symm h
  refine ⟨sel,rem,hm,?_,?_⟩
  · have h1:=ha.length_eq
    have h2:=hp.length_eq
    simp only [List.length_drop,h2] at h1
    omega
  · have h1:=perm_sum (ha.map price)
    have h2:=mask_sum (mask_map price h)
    simp only [List.map_drop,List.map_take,show sorted.map price=sortInt (xs.map price) from sortBy_map price xs] at h1 h2
    unfold AFProject.pref
    have h3:(sortInt (xs.map price)).length=xs.length:=by
      rw [(sortInt_perm _).length_eq,List.length_map]
    have hx:xs.length=(sortInt (xs.map price)).length:=h3.symm
    have h4: (sortInt (xs.map price)).take xs.length=sortInt (xs.map price):=by
      rw [hx,List.take_length]
    rw [h4]
    omega

theorem select_largest_prefix {α:Type u} (price:α→Int) (xs:List α) (v j:Nat)
    (hv:v≤xs.length) (hj:j≤v) :
    ∃ sel rem, Within v xs sel rem ∧ sel.length=j ∧
      (sel.map price).sum=
      AFProject.pref (sortInt ((xs.take v).map price)) v-
      AFProject.pref (sortInt ((xs.take v).map price)) (v-j) := by
  have hlen: (xs.take v).length=v:=by simp [List.length_take,Nat.min_eq_left hv]
  obtain ⟨sel,rem,hm,hj',hs⟩:=select_largest_by price (xs.take v) j (by omega)
  exact ⟨sel,rem++xs.drop v,within_take hm,hj',by simpa only [hlen] using hs⟩


namespace Actual
open P2775Temporal.Scan
open P2775Temporal.AFBridge
open AFVirtual (Edit editValid remCount payCount remSum cutSaved verticalSaved control)

structure Raw where
  r : Layer
  p : Pick
  x : Int

def toRaw (e:Edit):Raw:=⟨e.r,e.p,e.x⟩
def prot (q:Raw):Nat:=if q.p.stop=1∧0<q.p.m∧q.x<2 then 1 else 0
def paidSide (q:Raw):List Nat:=q.r.side.take q.p.m
def sideRemaining (q:Raw):List Nat:=(paidSide q).drop (prot q)
structure Source where
  position : Int
  centre : Bool
  depth : Nat

def sourcePrice (s:Source):Int:=s.position+s.depth
def center (q:Raw) (d:Int):List Source:=if q.r.realHole then [⟨d,true,0⟩] else []
def sideSource (d:Int) (z:Nat):Source:=⟨d,false,z⟩
def sides (q:Raw) (d:Int):List Source:=(sideRemaining q).map (sideSource d)
def unprotected (q:Raw) (d:Int):List Source:=center q d++sides q d

def allSupply (r:Layer) (d:Int):List Source:=
  (if r.realHole then [⟨d,true,0⟩] else []) ++ r.side.map (sideSource d)
def rawPay (q:Raw):Int:=AFVirtual.count q.r q.p

def rawOK (q:Raw):Prop:=q.p.m≤q.r.side.length ∧ q.p.stop≤q.r.canStop

theorem raw_ok_of_legal (q:Raw) (t:State) (h:LegalAF q.r t q.p q.x):rawOK q :=
  ⟨h.capacity,h.parking⟩
theorem prot_le (q:Raw):prot q≤q.p.m := by
  unfold prot; split <;> omega
theorem prot_le_station (q:Raw) (hq:rawOK q):prot q≤q.r.canStop := by
  have h:=hq.2
  unfold prot;split <;> omega
theorem paidSide_length (q:Raw) (hq:rawOK q):(paidSide q).length=q.p.m := by
  unfold paidSide; simp [List.length_take,Nat.min_eq_left hq.1]
theorem sideRemaining_length (q:Raw) (hq:rawOK q):(sideRemaining q).length=q.p.m-prot q := by
  simp [sideRemaining,List.length_drop,paidSide_length q hq]
theorem center_length (q:Raw) (d:Int):(center q d).length=q.r.realHole.toNat := by
  unfold center; cases q.r.realHole <;> simp
theorem unprotected_length (q:Raw) (d:Int) (hq:rawOK q):
    ((unprotected q d).length:Int)+prot q=rawPay q := by
  have hp:=prot_le q
  simp only [unprotected,List.length_append,center_length,sides,List.length_map,
    sideRemaining_length q hq,rawPay,AFVirtual.count]
  omega

theorem unprotected_subset_supply (q:Raw) (d:Int):
    (unprotected q d).Sublist (allSupply q.r d) := by
  have hs := (List.drop_sublist (prot q) (paidSide q)).trans (List.take_sublist q.p.m q.r.side)
  exact (List.Sublist.refl (center q d)).append (hs.map (sideSource d))

theorem side_map_depth (d:Int) (xs:List Nat):
    (xs.map (sideSource d)).map Source.depth=xs := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.map_cons,sideSource,Source.depth,ih]

theorem sum_cast (xs:List Nat):((xs.sum:Nat):Int)=(xs.map (fun z:Nat=>(z:Int))).sum := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.sum_cons,List.map_cons,Int.natCast_add,ih]

theorem nat_sum_append (xs ys:List Nat):(xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp only [List.cons_append,List.sum_cons,ih];omega

theorem mask_nat_sum {xs a b:List Nat} (h:Mask xs a b):xs.sum=a.sum+b.sum := by
  induction h <;> simp [List.sum_cons] <;> omega

theorem retained_side_price {q:Raw} {ret:List Nat}
    (hq:rawOK q) (hret:ret.Sublist (sideRemaining q))
    (hs:q.r.side.Pairwise (·≤·)) (n:Nat) (hn:n=ret.length+prot q) :
    (q.r.side.take n).sum ≤ (paidSide q |>.take (prot q)).sum+ret.sum := by
  let keep := (paidSide q).take (prot q)++ret
  have h1:=List.take_sublist (prot q) (paidSide q)
  have h2:(keep).Sublist (paidSide q):=by
    have hh:keep.Sublist ((paidSide q).take (prot q)++(paidSide q).drop (prot q)) :=
      (List.Sublist.refl _).append hret
    rw [List.take_append_drop] at hh
    exact hh
  have h3:keep.Sublist q.r.side := h2.trans (List.take_sublist _ _)
  have h4 : keep.length=n := by
    have hp:=prot_le q
    simp only [keep,List.length_append,List.length_take,paidSide_length q hq,Nat.min_eq_left hp]
    omega
  have hi:=AFVirtual.reselect_side_cheapest (h3.map (fun z:Nat=>(z:Int)))
    (List.Pairwise.map (fun z:Nat=>(z:Int)) (fun a b hab=>by change (a:Int)≤(b:Int); omega) hs)
  simp only [AFProject.pref,List.length_map,h4,←List.map_take] at hi
  have hkeep:keep.length≤keep.length:=by omega
  have htk:keep.take n=keep:=by rw [←h4,List.take_length]
  rw [htk,←sum_cast,←sum_cast] at hi
  simp only [keep,nat_sum_append] at hi
  omega


theorem mask_center_removed (q:Raw) (d:Int) {a b:List Source}
    (h:Mask (center q d) a b) :
    (q.r.realHole.toNat:Int)-((q.r.realHole&&a.isEmpty).toNat:Int)=a.length ∧
      (a.map Source.depth).sum=0 := by
  cases hr:q.r.realHole with
  | false=>
    simp [center,hr] at h
    cases h; simp [hr]
  | true=>
    simp [center,hr] at h
    cases h with
    | selected h =>cases h;simp [hr]
    | retained h =>cases h;simp [hr]

theorem unprotected_position (q:Raw) (d:Int) (s:Source) (hs:s∈unprotected q d) :
    s.position=d := by
  rw [unprotected,List.mem_append] at hs
  rcases hs with h|h
  · unfold center at h
    split at h
    · simp at h; subst s; rfl
    · simp at h
  · obtain ⟨z,hz,rfl⟩:=List.mem_map.mp h
    rfl

theorem price_sum (xs:List Source) (d:Int) (h:∀ s∈xs,s.position=d) :
    (xs.map sourcePrice).sum=d*xs.length+(xs.map (fun s:Source=>(s.depth:Int))).sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have h1:=h x (by simp)
    have h2:=ih (fun s hs=>h s (by simp [hs]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,sourcePrice,h1,h2,Int.natCast_succ,Int.mul_add,Int.mul_one]
    omega

theorem source_depth_cast (xs:List Source) :
    ((xs.map Source.depth).sum:Int)=(xs.map (fun s:Source=>(s.depth:Int))).sum := by
  rw [sum_cast,List.map_map]
  rfl

theorem local_selected_edit (q:Raw) (d:Int) {sel ret:List Source}
    (hq:rawOK q) (hs:q.r.side.Pairwise (·≤·)) (hm:Mask (unprotected q d) sel ret) :
    ∃ e:Edit, toRaw e=q ∧ editValid e ∧ remCount e=sel.length ∧ payCount e=rawPay q ∧
      (sel.map sourcePrice).sum≤d*remCount e+
        ((q.r.side.take q.p.m).sum:Int)-(q.r.side.take e.m).sum := by
  obtain ⟨ac,bc,as,bs,mc,ms,hsel,hret⟩:=mask_split (show Mask (center q d++sides q d) sel ret from hm)
  obtain ⟨hcenter,hcenterDepth⟩:=mask_center_removed q d mc
  have hms:=mask_map Source.depth ms
  rw [show (sides q d).map Source.depth=sideRemaining q by unfold sides;apply side_map_depth] at hms
  have hsum:=mask_nat_sum hms
  have hbs:= (mask_sublist hms).2
  have hlen:=mask_length hms
  simp only [List.length_map,sideRemaining_length q hq] at hlen
  have hp:=prot_le q
  let e:Edit:=⟨q.r,q.p,q.x,ac.isEmpty,bs.length+prot q⟩
  have he:toRaw e=q:=by cases q;rfl
  have hev:editValid e:=by
    constructor
    · change bs.length+prot q≤q.p.m;omega
    · intro hh;change 0<bs.length+prot q
      change q.p.stop=1∧0<q.p.m∧q.x<2 at hh
      have hx:prot q=1:=by simp [prot,hh]
      omega
  have hr:remCount e=sel.length := by
    simp only [remCount,AFVirtual.removed,AFVirtual.count,AFVirtual.editLayer,AFVirtual.editPick,e,hsel,List.length_append]
    omega
  have hpay:payCount e=rawPay q:=rfl
  have hkeep: e.m=(bs.map Source.depth).length+prot q:=by simp [e]
  have hcost:=retained_side_price hq hbs hs e.m hkeep
  have htake:(paidSide q).take (prot q)++sideRemaining q=paidSide q:=List.take_append_drop _ _
  have hside:=congrArg List.sum htake
  rw [nat_sum_append] at hside
  have hpSum:(sel.map Source.depth).sum=(as.map Source.depth).sum := by
    simp only [hsel,List.map_append,nat_sum_append,hcenterDepth,Nat.zero_add]
  have hz:=price_sum sel d (fun s h=>unprotected_position q d s ((mask_sublist hm).1.subset h))
  rw [←source_depth_cast,hpSum,←hr] at hz
  refine ⟨e,he,hev,hr,hpay,?_⟩
  change (sel.map sourcePrice).sum≤d*remCount e+(paidSide q).sum-(q.r.side.take e.m).sum
  omega


def stream (d:Int):List Raw→List Source
  | []=>[]
  | q::qs=>unprotected q d++stream (d+1) qs

def supplyStream (d:Int):List Layer→List Source
  | []=>[]
  | r::rs=>allSupply r d++supplyStream (d+1) rs

def protectedTotal : List Raw→Nat
  | []=>0
  | q::qs=>prot q+protectedTotal qs

def stationTotal : List Raw→Nat
  | []=>0
  | q::qs=>q.r.canStop+stationTotal qs

def payTotal : List Raw→Int
  | []=>0
  | q::qs=>rawPay q+payTotal qs

theorem stream_subset (d:Int) (qs:List Raw):
    (stream d qs).Sublist (supplyStream d (qs.map Raw.r)) := by
  induction qs generalizing d with
  | nil=>exact .slnil
  | cons q qs ih=>exact (unprotected_subset_supply q d).append (ih (d+1))

theorem stream_append (d:Int) (qs ps:List Raw) :
    stream d (qs++ps)=stream d qs++stream (d+qs.length) ps := by
  induction qs generalizing d with
  | nil=>simp [stream]
  | cons q qs ih=>
    simp only [List.cons_append,stream,ih,List.append_assoc,List.length_cons,Int.natCast_succ]
    rw [show d+1+(qs.length:Int)=d+((qs.length:Int)+1) by omega]

theorem protectedTotal_bound (qs:List Raw) (h:∀ q∈qs,rawOK q):
    protectedTotal qs≤stationTotal qs := by
  induction qs with
  | nil=>simp [protectedTotal,stationTotal]
  | cons q qs ih=>
    have hq:=prot_le_station q (h q (by simp))
    have ht:=ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))
    simp only [protectedTotal,stationTotal]; omega

theorem pay_total (d:Int) (qs:List Raw) (h:∀ q∈qs,rawOK q):
    ((stream d qs).length:Int)+protectedTotal qs=payTotal qs := by
  induction qs generalizing d with
  | nil=>rfl
  | cons q qs ih=>
    have hp:=unprotected_length q d (h q (by simp))
    have ht:=ih (d+1) (fun q hq=>h q (List.mem_cons_of_mem _ hq))
    simp only [stream,List.length_append,protectedTotal,payTotal,Int.natCast_add]
    omega

theorem edits_from_selection {qs:List Raw} (d:Int) (v:Nat) (budget paid:Int)
    {sel ret:List Source} (hmask:Within v (stream d qs) sel ret)
    (hraw:∀ q∈qs,rawOK q ∧ q.r.side.Pairwise (·≤·))
    (hbound:0<sel.length → paid+v+protectedTotal qs≤budget+6) :
    ∃ es:List Edit, es.map toRaw=qs ∧
       (∀ e∈es,editValid e) ∧
       remSum es=sel.length ∧ AFVirtual.control budget paid es ∧
       (sel.map sourcePrice).sum≤AFVirtual.posBill d es+verticalSaved es := by
  induction qs generalizing d v paid sel ret with
  | nil=>
    simp only [stream] at hmask
    cases hmask
    exact ⟨[],rfl,by simp,by simp [remSum],by simp [AFVirtual.control],
      by simp [AFVirtual.posBill,verticalSaved]⟩
  | cons q qs ih=>
    obtain ⟨sa,ra,sb,rb,hm,ht,hsel,hret⟩:=
      within_split (show Within v (unprotected q d++stream (d+1) qs) sel ret from hmask)
    obtain ⟨e,heraw,hev,hrem,hpay,hcost⟩:=
      local_selected_edit q d (hraw q (by simp)).1 (hraw q (by simp)).2 hm
    have htailraw:∀ q∈qs,rawOK q ∧ q.r.side.Pairwise (·≤·):=fun q h=>hraw q (List.mem_cons_of_mem _ h)
    have hbl:=within_count ht
    have hq:=unprotected_length q d (hraw q (by simp)).1
    have hb':0<sb.length → paid+payCount e+(v-(unprotected q d).length:Nat)+protectedTotal qs≤budget+6 := by
      intro hp
      have hvl:(unprotected q d).length≤v:=by omega
      have hsel':0<sel.length:=by rw [hsel,List.length_append];omega
      have hh:=hbound hsel'
      simp only [protectedTotal,Int.natCast_add] at hh
      rw [hpay]
      omega
    obtain ⟨es,hesraw,hesvalid,hesrem,hescontrol,hescost⟩:=
      ih (d+1) (v-(unprotected q d).length) (paid+payCount e) ht htailraw hb'
    refine ⟨e::es,by simp [heraw,hesraw],?_,?_,?_,?_⟩
    · intro e' hm';rcases List.mem_cons.mp hm' with rfl|he'
      · exact hev
      · exact hesvalid e' he'
    · simp only [remSum,hrem,hesrem,hsel,List.length_append,Int.natCast_add]
    · refine ⟨?_,hescontrol⟩
      intro hp
      have hp':0<sb.length:=by omega
      have hb:=hb' hp'
      omega
    · rw [hsel,List.map_append,AFKernels.sum_append_int]
      simp only [AFVirtual.posBill,verticalSaved]
      have h1:e.r=q.r:=congrArg Raw.r heraw
      have h2:e.p=q.p:=congrArg Raw.p heraw
      rw [h1,h2]
      omega


abbrev out := P2775Temporal.AFBridge.out
abbrev cut := P2775Temporal.AFBridge.cut

inductive RawTrace : State→List Raw→State→Int→Prop
  | nil (t:State):RawTrace t [] t 0
  | cons {t q qs u n}: LegalAF q.r t q.p q.x →
    RawTrace (out q.r t q.p q.x) qs u n →
    RawTrace t (q::qs) u ((fee q.r q.p q.x:Int)+cut (out q.r t q.p q.x)+n)

theorem raw_from_run {t:State} {rs:List Layer} {c:Int} (h:Run t rs c):
    ∃ qs u, qs.map Raw.r=rs ∧ RawTrace t qs u c ∧ Finished u := by
  induction h with
  | @nil t h=>exact ⟨[],t,rfl,.nil t,h⟩
  | @cons t r p x rs n g h ih=>
    obtain ⟨qs,u,hr,hq,hf⟩:=ih
    exact ⟨⟨r,p,x⟩::qs,u,by simp [hr],.cons g hq,hf⟩

theorem raw_from_greedy {t:State} {rs:List Layer} {c:Int} (h:GreedyRun t rs c):
    ∃ qs u, qs.map Raw.r=rs ∧ RawTrace t qs u c ∧ Finished u :=
  raw_from_run (greedy_sound h)

theorem raw_to_run {t:State} {qs:List Raw} {u:State} {c:Int} (h:RawTrace t qs u c) (hf:Finished u):
    Run t (qs.map Raw.r) c := by
  induction h with
  | nil t=>exact .nil hf
  | cons g h ih=>exact .cons g (ih hf)

theorem raw_ok {t:State} {qs:List Raw} {u:State} {c:Int} (h:RawTrace t qs u c) :
    ∀ q∈qs,rawOK q := by
  induction h with
  | nil _=>simp
  | @cons t q qs u n g h ih=>
    intro q' h'
    rcases List.mem_cons.mp h' with rfl|h'
    · exact raw_ok_of_legal q' t g
    · exact ih q' h'

theorem raw_debt_payment {t:State} {qs:List Raw} {u:State} {c:Int} (h:RawTrace t qs u c) :
    t.b-u.b≤payTotal qs := by
  induction h with
  | nil _=>simp [payTotal]
  | @cons t q qs u n g h ih=>
    have hh:=AFVirtual.orig_out_lower q.r t q.p q.x g
    change t.b-AFVirtual.count q.r q.p≤(out q.r t q.p q.x).b at hh
    simp only [payTotal,rawPay]
    omega

theorem raw_to_original {t:State} {qs:List Raw} {u:State} {c:Int}
    (h:RawTrace t qs u c) (es:List Edit) (he:es.map toRaw=qs):
    AFVirtual.Original t es u c := by
  induction h generalizing es with
  | nil t=>
    cases es with
    | nil=>exact .nil t
    | cons e es=>simp at he
  | @cons t q qs u n g h ih=>
    cases es with
    | nil=>simp at he
    | cons e es=>
      simp only [List.map_cons,List.cons.injEq] at he
      obtain ⟨h1,h2⟩:=he
      subst q
      exact .cons g (ih es h2)

theorem raw_split {t:State} {qs ps:List Raw} {u:State} {c:Int} (h:RawTrace t (qs++ps) u c) :
    ∃ mid a b,RawTrace t qs mid a∧RawTrace mid ps u b∧c=a+b := by
  induction qs generalizing t c with
  | nil=>exact ⟨t,0,c,.nil t,h,by omega⟩
  | cons q qs ih=>
    cases h with
    | cons g h =>
      obtain ⟨mid,a,b,h1,h2,h3⟩:=ih h
      exact ⟨mid,_,b,.cons g h1,h2,by omega⟩

-- First zero-debt cut exists along a complete actual run started with
-- positive debt. This theorem does not claim the short-window bound.
theorem first_zero {t:State} {qs:List Raw} {u:State} {c:Int}
    (h:RawTrace t qs u c) (hb:0<t.b) (hf:u.b=0) :
    ∃ front back mid a b,qs=front++back ∧ 0<front.length ∧
      RawTrace t front mid a ∧ RawTrace mid back u b ∧ mid.b=0 ∧ c=a+b := by
  induction h with
  | nil t=>omega
  | @cons t q qs u n g h ih=>
    let w := out q.r t q.p q.x
    by_cases hw:w.b=0
    · exact ⟨[q],qs,w,_,n,rfl,by simp,.cons g (.nil w),h,hw,by omega⟩
    · have hv:Valid w:=out_valid g
      have hwb:0<w.b:=by have :=hv.2.2;omega
      obtain ⟨front,back,mid,a,b,he,hpos,h1,h2,hz,hc⟩:=ih hwb hf
      exact ⟨q::front,back,mid,_,b,by simp [he],by simp,.cons g h1,h2,hz,by omega⟩

theorem paid_len_to_zero {t:State} {qs:List Raw} {mid:State} {c:Int}
    (h:RawTrace t qs mid c) (hf:mid.b=0) (v:Nat) (hb:t.b=32+v) (hs:stationTotal qs≤6) (d:Int) :
    v≤(stream d qs).length := by
  have hpay:=raw_debt_payment h
  have hraw:=raw_ok h
  have hp:=pay_total d qs hraw
  have hpr:=protectedTotal_bound qs hraw
  omega

def fullPriceList (d:Int) (rs:List Layer) : List Int:=
  (supplyStream d rs).map sourcePrice

theorem supply_append (d:Int) (rs ts:List Layer) :
    supplyStream d (rs++ts)=supplyStream d rs++supplyStream (d+rs.length) ts := by
  induction rs generalizing d with
  | nil=>simp [supplyStream]
  | cons r rs ih=>
    simp only [List.cons_append,supplyStream,ih,List.append_assoc,List.length_cons,Int.natCast_succ]
    rw [show d+1+(rs.length:Int)=d+((rs.length:Int)+1) by omega]

theorem selected_window_lower_bound (qs:List Raw) (rs:List Layer) (d:Int) (v:Nat)
    (hprefix:∃ ts,rs=qs.map Raw.r++ts) (hv:v≤(stream d qs).length) (j:Nat) (hj:j≤v) :
    AFProject.pref (sortInt (fullPriceList d rs)) v-
      AFProject.pref (sortInt (fullPriceList d rs)) (v-j) ≤
    AFProject.pref (sortInt (((stream d qs).take v).map sourcePrice)) v-
      AFProject.pref (sortInt (((stream d qs).take v).map sourcePrice)) (v-j) := by
  obtain ⟨ts,hp⟩:=hprefix
  have h1:((stream d qs).take v).Sublist (supplyStream d (qs.map Raw.r)):=
    (List.take_sublist _ _).trans (stream_subset d qs)
  have h2:(supplyStream d (qs.map Raw.r)).Sublist (supplyStream d rs):=by
    rw [hp,supply_append]
    simpa only [List.append_nil] using (List.Sublist.refl (supplyStream d (qs.map Raw.r))).append (List.nil_sublist (supplyStream (d+(qs.map Raw.r).length) ts))
  have h3:=sortInt_sublist ((h1.trans h2).map sourcePrice)
  have hlen:(sortInt (((stream d qs).take v).map sourcePrice)).length=v:=by
    rw [(sortInt_perm _).length_eq,List.length_map,List.length_take,Nat.min_eq_left hv]
  have hh:=AFVirtual.largest_deleted_savings h3 (sortInt_sorted _) j (by omega)
  simpa only [hlen, fullPriceList] using hh


theorem window_selection_replay
    {old mid new:State} {front:List Raw} {c:Int}
    (trace:RawTrace old front mid c) (hzero:mid.b=0)
    (v j:Nat) (hj:j≤v) (hdebt:old.b=32+v)
    (hrel:AFVirtual.Rel old new j) (hstation:stationTotal front≤6)
    (hsorted:∀ q∈front,q.r.side.Pairwise (·≤·))
    (d:Int) (window:List Layer) (hwindow:∃ rest,window=front.map Raw.r++rest) :
    ∃ es w c',es.map toRaw=front ∧ AFVirtual.Edited new es w c' ∧
      AFVirtual.Rel mid w 0 ∧ remSum es=j ∧
      AFProject.pref (sortInt (fullPriceList d window)) v-
        AFProject.pref (sortInt (fullPriceList d window)) (v-j) ≤ c-c'+d*j := by
  have hraw:=raw_ok trace
  have hlen:=paid_len_to_zero trace hzero v hdebt hstation d
  obtain ⟨sel,ret,hsel,hj',hcost⟩:=select_largest_prefix sourcePrice (stream d front) v j hlen hj
  have hpr:=protectedTotal_bound front hraw
  obtain ⟨es,heraw,hevalid,hrem,hctrl,hsave⟩:=
    edits_from_selection d v v 0 hsel (fun q h=>⟨hraw q h,hsorted q h⟩) (by intro _;omega)
  have hrem':remSum es=j:=by omega
  have hrun:=raw_to_original trace es heraw
  obtain ⟨w,c',hed,hrel',hfee⟩:=AFVirtual.replay_controlled hrun new v 0
    (by rwa [hrem']) (by omega) hevalid hctrl
  have hwindow':=selected_window_lower_bound front window d v hwindow hlen j hj
  have hbill:=AFVirtual.posBill_offset es d
  have hcut:=AFVirtual.cutSaved_eq_position es
  rw [hrem'] at hbill
  refine ⟨es,w,c',heraw,hed,hrel',hrem',?_⟩
  omega

def editedLayers (es:List Edit):List Layer :=
  es.map (fun e=>AFVirtual.editLayer e.r e.keep)

theorem replay_dom {old new:State} (h:AFVirtual.Rel old new 0) : Dom new old := by
  obtain ⟨_,_,ha,hk,hb,_⟩:=h
  unfold Dom net
  exact ⟨by omega,by omega,by omega⟩

theorem edited_append_run {new w:State} {es:List Edit} {c:Int}
    (h:AFVirtual.Edited new es w c) {rs:List Layer} {n:Int} (g:Run w rs n) :
    Run new (editedLayers es++rs) (c+n) := by
  induction h with
  | nil t=>simpa [editedLayers] using g
  | @cons t e es u m h ht ih=>
    have hh:=P2775Temporal.AFBridge.Run.cons h (ih g)
    simp only [editedLayers,List.map_cons,List.cons_append] at hh ⊢
    simpa [Int.add_assoc] using hh

theorem editedLayers_unchanged (es:List Edit) (he:∀ e∈es,e.keep=true):
    editedLayers es=(es.map toRaw).map Raw.r := by
  induction es with
  | nil=>rfl
  | cons e es ih=>
    have h:=he e (by simp)
    have ht:=ih (fun e h=>he e (List.mem_cons_of_mem _ h))
    simp only [editedLayers,List.map_cons] at ht ⊢
    rw [ht]
    simp [toRaw,AFVirtual.editLayer,h]

-- If all edits remove only side suppliers, the replay is a valid actual
-- AF run on the original layer list. If any center was dropped this
-- theorem explicitly does not discharge the mandatory-center obligation.
theorem window_replay_with_suffix
    {old mid new:State} {front:List Raw} {c:Int}
    (trace:RawTrace old front mid c) (hzero:mid.b=0)
    (v j:Nat) (hj:j≤v) (hdebt:old.b=32+v)
    (hrel:AFVirtual.Rel old new j) (hstation:stationTotal front≤6)
    (hsorted:∀ q∈front,q.r.side.Pairwise (·≤·))
    (d:Int) (window:List Layer) (hwindow:∃ rest,window=front.map Raw.r++rest)
    (suffix:List Layer) (tail:Int) (g:Run mid suffix tail) :
    ∃ es n,es.map toRaw=front ∧ Run new (editedLayers es++suffix) n ∧
      AFProject.pref (sortInt (fullPriceList d window)) v-
        AFProject.pref (sortInt (fullPriceList d window)) (v-j) ≤ c+tail-n+d*j ∧
      ((∀ e∈es,e.keep=true) → Run new (front.map Raw.r++suffix) n) := by
  obtain ⟨es,w,c',he,hed,hrel',hr,hsave⟩:=
    window_selection_replay trace hzero v j hj hdebt hrel hstation hsorted d window hwindow
  obtain ⟨n,hn,hg⟩:=greedy_complete g hrel'.2.1 (replay_dom hrel')
  have hrun:=edited_append_run hed (greedy_sound hg)
  refine ⟨es,c'+n,he,hrun,by omega,?_⟩
  intro hkeep
  rw [editedLayers_unchanged es hkeep,he] at hrun
  exact hrun

end Actual
end AFSelection

#print axioms AFSelection.mask_sublist
#print axioms AFSelection.mask_length
#print axioms AFSelection.mask_none
#print axioms AFSelection.mask_all
#print axioms AFSelection.mask_append
#print axioms AFSelection.mask_split
#print axioms AFSelection.mask_drop_top
#print axioms AFSelection.mask_perm
#print axioms AFSelection.perm_move_head
#print axioms AFSelection.mask_perm_part
#print axioms AFSelection.mask_sum
#print axioms AFSelection.sortInt_perm
#print axioms AFSelection.sortInt_sorted
#print axioms AFSelection.perm_sum
#print axioms AFSelection.sortInt_sublist
#print axioms AFSelection.select_largest
#print axioms AFSelection.within_mask
#print axioms AFSelection.within_count
#print axioms AFSelection.within_none
#print axioms AFSelection.within_take
#print axioms AFSelection.within_split
#print axioms AFSelection.sortBy_perm
#print axioms AFSelection.sortBy_map
#print axioms AFSelection.mask_map
#print axioms AFSelection.select_largest_by
#print axioms AFSelection.select_largest_prefix
#print axioms AFSelection.Actual.raw_ok_of_legal
#print axioms AFSelection.Actual.prot_le
#print axioms AFSelection.Actual.prot_le_station
#print axioms AFSelection.Actual.paidSide_length
#print axioms AFSelection.Actual.sideRemaining_length
#print axioms AFSelection.Actual.center_length
#print axioms AFSelection.Actual.unprotected_length
#print axioms AFSelection.Actual.unprotected_subset_supply
#print axioms AFSelection.Actual.side_map_depth
#print axioms AFSelection.Actual.sum_cast
#print axioms AFSelection.Actual.nat_sum_append
#print axioms AFSelection.Actual.mask_nat_sum
#print axioms AFSelection.Actual.retained_side_price
#print axioms AFSelection.Actual.mask_center_removed
#print axioms AFSelection.Actual.unprotected_position
#print axioms AFSelection.Actual.price_sum
#print axioms AFSelection.Actual.source_depth_cast
#print axioms AFSelection.Actual.local_selected_edit
#print axioms AFSelection.Actual.stream_subset
#print axioms AFSelection.Actual.stream_append
#print axioms AFSelection.Actual.protectedTotal_bound
#print axioms AFSelection.Actual.pay_total
#print axioms AFSelection.Actual.edits_from_selection
#print axioms AFSelection.Actual.raw_from_run
#print axioms AFSelection.Actual.raw_from_greedy
#print axioms AFSelection.Actual.raw_to_run
#print axioms AFSelection.Actual.raw_ok
#print axioms AFSelection.Actual.raw_debt_payment
#print axioms AFSelection.Actual.raw_to_original
#print axioms AFSelection.Actual.raw_split
#print axioms AFSelection.Actual.first_zero
#print axioms AFSelection.Actual.paid_len_to_zero
#print axioms AFSelection.Actual.supply_append
#print axioms AFSelection.Actual.selected_window_lower_bound
#print axioms AFSelection.Actual.window_selection_replay
#print axioms AFSelection.Actual.replay_dom
#print axioms AFSelection.Actual.edited_append_run
#print axioms AFSelection.Actual.editedLayers_unchanged
#print axioms AFSelection.Actual.window_replay_with_suffix
