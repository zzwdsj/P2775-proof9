import AFProbe
import Std
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
namespace AFKernels
def pos (x : Int) : Int := max 0 x
def baseAvail (a j : Int) : Int := pos (a-j)
def signedDebt (a b j h : Int) : Int := b+pos (j-a)-h
def avail (a b j h : Int) : Int := baseAvail a j + pos (-signedDebt a b j h)
def debt (a b j h : Int) : Int := pos (signedDebt a b j h)
def use (a : Int) : Int := min a 1
def raw (a b h : Int) : Int := b+1-use a-h
theorem ordinary_avail (a b j H h : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : 0 ≤ j) (hH : 0 ≤ H) (hHj : H ≤ j) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    avail a b (j+1) (H+h) =
      avail a b j H - use (avail a b j H) +
      pos (-raw (avail a b j H) (debt a b j H) h) := by
  unfold avail debt baseAvail signedDebt raw use pos
  omega
theorem ordinary_debt (a b j H h : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : 0 ≤ j) (hH : 0 ≤ H) (hHj : H ≤ j) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    debt a b (j+1) (H+h) =
      pos (raw (avail a b j H) (debt a b j H) h) := by
  unfold avail debt baseAvail signedDebt raw use pos
  omega

def zeros (a b l j H : Int) (hs : List Bool) : Int :=
  match hs with
  | [] => 0
  | h::rest =>
    let v : Int := if h then 1 else 0
    baseAvail a (j+1) + l + ((signedDebt a b (j+1) (H+v)).natAbs : Int)
      + zeros a b l (j+1) (H+v) rest
structure State where
  a : Int
  l : Int
  b : Int
  cost : Int
deriving DecidableEq, Repr
def step (s : State) (h y : Bool) : State :=
  let hi : Int := if h then 1 else 0
  let yi : Int := if y then 1 else 0
  let B := raw s.a s.b hi
  let A := s.a-use s.a + pos (-B)
  let L := s.l+yi
  let D := pos B
  ⟨A,L,D,s.cost+A+L+D⟩
def run (s : State) (hs ys : List Bool) : State :=
  match hs,ys with
  | h::hs,y::ys => run (step s h y) hs ys
  | _,_ => s
def countTrue : List Bool → Int
  | [] => 0
  | h::hs => (if h then 1 else 0) + countTrue hs
def releaseArea (ys : List Bool) : Int :=
  match ys with
  | [] => 0
  | h::rest => (if h then (rest.length : Int)+1 else 0) + releaseArea rest
theorem countTrue_bound (ys : List Bool) : 0 ≤ countTrue ys ∧ countTrue ys ≤ (ys.length : Int) := by
  induction ys with
  | nil => simp [countTrue]
  | cons y ys ih =>
    cases y <;> simp [countTrue] <;> omega
theorem cut_fee (a b j H : Int) : avail a b j H + debt a b j H =
   baseAvail a j + ((signedDebt a b j H).natAbs : Int) := by
   unfold avail debt pos
   omega
theorem zeros_shift (a b l u j H : Int) (hs : List Bool) :
    zeros a b (l+u) j H hs = zeros a b l j H hs + (hs.length : Int)*u := by
  induction hs generalizing j H with
  | nil => simp [zeros]
  | cons h hs ih =>
    simp only [zeros, List.length_cons, Int.natCast_succ, Int.add_mul]
    rw [ih]
    omega
theorem run_closed_general (a b l j H c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : 0 ≤ j) (hH : 0 ≤ H) (hHj : H ≤ j)
    (hs ys : List Bool) (hlen : hs.length = ys.length) :
    run ⟨avail a b j H,l,debt a b j H,c⟩ hs ys =
      ⟨avail a b (j+(hs.length : Int)) (H+countTrue hs),
       l+countTrue ys, debt a b (j+(hs.length : Int)) (H+countTrue hs),
       c+zeros a b l j H hs+releaseArea ys⟩ := by
  induction hs generalizing l j H c ys with
  | nil =>
    cases ys <;> simp_all [run, zeros, countTrue, releaseArea]
  | cons h hs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hl : hs.length = ys.length := by simpa using hlen
      have hv0 : 0 ≤ (if h then (1:Int) else 0) := by split <;> omega
      have hv1 : (if h then (1:Int) else 0) ≤ 1 := by split <;> omega
      have hA := ordinary_avail a b j H (if h then 1 else 0) ha hb hj hH hHj hv0 hv1
      have hB := ordinary_debt a b j H (if h then 1 else 0) ha hb hj hH hHj hv0 hv1
      simp only [run, step]
      rw [← hA,← hB]
      rw [ih _ _ _ _ (by omega) (by omega) (by omega) _ hl]
      simp only [countTrue,zeros,releaseArea,List.length_cons,Int.natCast_succ]
      rw [zeros_shift]
      congr 1
      · simp [Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · omega
      · simp [Int.add_assoc, Int.add_comm, Int.add_left_comm]
      · have hf := cut_fee a b (j+1) (H+(if h then 1 else 0))
        cases y <;> simp_all <;> omega
theorem releaseArea_bound (ys : List Bool) :
    countTrue ys * (countTrue ys+1) ≤ 2 * releaseArea ys := by
  induction ys with
  | nil => simp [countTrue, releaseArea]
  | cons y ys ih =>
    have hb := countTrue_bound ys
    cases y <;> simp only [countTrue, releaseArea, Bool.false_eq_true, if_false, if_true, Bool.true_eq, Int.zero_add]
    · exact ih
    · simp only [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one] at ih ⊢
      omega
theorem true_count (n : Nat) : countTrue (List.replicate n true) = (n : Int) := by
  induction n with
  | zero => simp [List.replicate, countTrue]
  | succ n ih => simp [List.replicate_succ,countTrue,ih]; omega
theorem true_area (n : Nat) : 2*releaseArea (List.replicate n true) = (n:Int)*((n:Int)+1) := by
  induction n with
  | zero => simp [List.replicate,releaseArea]
  | succ n ih =>
    simp only [List.replicate_succ, releaseArea, if_true, List.length_replicate,Int.natCast_succ,Int.mul_add,Int.add_mul,Int.one_mul,Int.mul_one] at *
    omega
theorem append_false_count (n : Nat) (ys : List Bool) :
    countTrue (List.replicate n false ++ ys) = countTrue ys := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,countTrue,ih]
theorem append_false_area (n : Nat) (ys : List Bool) :
    releaseArea (List.replicate n false ++ ys) = releaseArea ys := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,releaseArea,ih]
def lastReleases (r Y : Nat) : List Bool :=
  List.replicate (r-Y) false ++ List.replicate Y true
theorem lastReleases_spec (r Y : Nat) (hy : Y ≤ r) :
    (lastReleases r Y).length = r ∧
    countTrue (lastReleases r Y) = (Y:Int) ∧
    2*releaseArea (lastReleases r Y) = (Y:Int)*((Y:Int)+1) := by
  unfold lastReleases
  rw [append_false_count,append_false_area,true_count,true_area]
  simp; omega
theorem lastReleases_optimal (ys : List Bool) (Y : Nat) (hy : countTrue ys = (Y:Int)) :
    releaseArea (lastReleases ys.length Y) ≤ releaseArea ys := by
  have hy' : Y ≤ ys.length := by
    have h := countTrue_bound ys
    omega
  have h := (lastReleases_spec ys.length Y hy').2.2
  have h' := releaseArea_bound ys
  rw [hy] at h'
  omega
theorem closed_initial (a b l c : Int) (ha:0≤a) (hb:0≤b)
    (hs ys : List Bool) (hl : hs.length = ys.length) :
    run ⟨a,l,b,c⟩ hs ys =
      ⟨avail a b (hs.length:Int) (countTrue hs), l+countTrue ys,
       debt a b (hs.length:Int) (countTrue hs), c+zeros a b l 0 0 hs+releaseArea ys⟩ := by
  have h0 : avail a b 0 0 = a := by unfold avail baseAvail signedDebt pos; omega
  have h1 : debt a b 0 0 = b := by unfold debt signedDebt pos; omega
  have he := run_closed_general a b l 0 0 c ha hb (by omega) (by omega) (by omega) hs ys hl
  simpa [h0,h1] using he
theorem ordinary_chain_iff (a b l c : Int) (ha:0≤a) (hb:0≤b)
   (hs : List Bool) (Y : Nat) (hy : Y≤hs.length) (B : Int) :
   (∃ ys : List Bool, ys.length = hs.length ∧ countTrue ys = (Y:Int) ∧
      (run ⟨a,l,b,c⟩ hs ys).cost ≤ B) ↔
   c + zeros a b l 0 0 hs + (Y:Int)*((Y:Int)+1)/2 ≤ B := by
  have hsp := lastReleases_spec hs.length Y hy
  have htri : releaseArea (lastReleases hs.length Y) = (Y:Int)*((Y:Int)+1)/2 := by omega
  constructor
  · rintro ⟨ys,hl,hY,hB⟩
    have he := closed_initial a b l c ha hb hs ys hl.symm
    rw [he] at hB
    have hmin := lastReleases_optimal ys Y hY
    rw [hl,htri] at hmin
    simp at hB
    omega
  · intro hB
    refine ⟨lastReleases hs.length Y,hsp.1,hsp.2.1,?_⟩
    rw [closed_initial a b l c ha hb hs (lastReleases hs.length Y) hsp.1.symm]
    simp
    rw [htri]
    exact hB

def whiteArea (x H : Int) (hs : List Bool) : Int :=
  match hs with
  | [] => 0
  | h::rest =>
    let H' := H + (if h then 1 else 0)
    ((x-H').natAbs:Int) + whiteArea x H' rest
def blackArea (x q : Int) (hs : List Bool) : Int :=
  match hs with
  | [] => 0
  | h::rest =>
    let q' := q + (if h then 0 else 1)
    ((q'-x).natAbs:Int) + blackArea x q' rest
theorem zeros_left (a b l j H : Int) (hs : List Bool) (hj: j+(hs.length:Int) ≤ a) :
    2*zeros a b l j H hs =
      2*(hs.length:Int)*(a-j+l) - (hs.length:Int)*((hs.length:Int)+1)
      + 2*whiteArea b H hs := by
  induction hs generalizing j H with
  | nil => simp [zeros,whiteArea]
  | cons h hs ih =>
    simp only [zeros,whiteArea,List.length_cons,Int.natCast_succ] at *
    have hf : baseAvail a (j+1) = a-(j+1) := by unfold baseAvail pos; omega
    have hs' : signedDebt a b (j+1) (H+(if h then 1 else 0)) =
                 b-(H+(if h then 1 else 0)) := by unfold signedDebt pos; omega
    rw [hf,hs']
    have h := ih (j+1) (H+(if h then 1 else 0)) (by omega)
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one] at *
    omega
theorem zeros_right (a b l j H : Int) (hs : List Bool) (hj:a≤j) :
    zeros a b l j H hs = (hs.length:Int)*l + blackArea (a-b) (j-H) hs := by
  induction hs generalizing j H with
  | nil => simp [zeros,blackArea]
  | cons h hs ih =>
    simp only [zeros,blackArea,List.length_cons,Int.natCast_succ]
    have ha : baseAvail a (j+1) = 0 := by unfold baseAvail pos; omega
    have hd : signedDebt a b (j+1) (H+(if h then 1 else 0)) =
        j-H+(if h then 0 else 1)-(a-b) := by
      unfold signedDebt pos; cases h <;> simp <;> omega
    rw [ha,hd, ih (j+1) (H+(if h then 1 else 0)) (by omega)]
    have he : j+1-(H+(if h then 1 else 0)) = j-H+(if h then 0 else 1) := by cases h <;> simp <;> omega
    rw [he]
    simp only [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one]
    omega
theorem zeros_append (a b l j H : Int) (xs ys : List Bool) :
    zeros a b l j H (xs++ys) = zeros a b l j H xs +
      zeros a b l (j+(xs.length:Int)) (H+countTrue xs) ys := by
  induction xs generalizing j H with
  | nil => simp [zeros,countTrue]
  | cons h xs ih =>
    simp only [List.cons_append,zeros,countTrue,List.length_cons,Int.natCast_succ]
    rw [ih]
    simp [Int.add_assoc,Int.add_comm,Int.add_left_comm]
theorem zeros_split (a b l : Int) (xs ys : List Bool)
    (hd:(xs.length:Int)≤a) (hy:ys=[] ∨ a=(xs.length:Int)) :
    zeros a b l 0 0 (xs++ys) =
      ((xs.length:Int)+(ys.length:Int))*l+(xs.length:Int)*a
      -(xs.length:Int)*((xs.length:Int)+1)/2
      + whiteArea b 0 xs + blackArea (a-b) ((xs.length:Int)-countTrue xs) ys := by
  rw [zeros_append]
  have h1 := zeros_left a b l 0 0 xs (by omega)
  have h2 : zeros a b l (0+(xs.length:Int)) (0+countTrue xs) ys =
      (ys.length:Int)*l + blackArea (a-b) ((xs.length:Int)-countTrue xs) ys := by
    rcases hy with hy|hy
    · simp [hy,zeros,blackArea]
    · simpa using zeros_right a b l (0+(xs.length:Int)) (0+countTrue xs) ys (by omega)
  rw [h2]
  have hp := true_area xs.length
  simp only [Int.sub_zero,Int.zero_add,Int.mul_add,Int.add_mul,Int.mul_assoc] at *
  omega
theorem area_low (xs : List Int) (x : Int) (h : ∀ v ∈ xs, v ≤ x) :
    (xs.map fun v => ((v-x).natAbs:Int)).sum = (xs.length:Int)*x - xs.sum := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    have hv := h v (by simp)
    have hx : ∀ w ∈ xs, w ≤ x := by intro w hw; exact h w (by simp [hw])
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    rw [ih hx]
    omega
theorem area_high (xs : List Int) (x : Int) (h : ∀ v ∈ xs, x ≤ v) :
    (xs.map fun v => ((v-x).natAbs:Int)).sum = xs.sum-(xs.length:Int)*x := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    have hv := h v (by simp)
    have hx : ∀ w ∈ xs, x ≤ w := by intro w hw; exact h w (by simp [hw])
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    rw [ih hx]
    omega
theorem sum_append_int (xs ys : List Int) : (xs++ys).sum = xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons v xs ih => simp [List.sum_cons,ih,Int.add_assoc]
theorem heights_area (xs ys : List Int) (x : Int)
    (hx : ∀ v ∈ xs, v≤x) (hy : ∀ v ∈ ys, x≤v):
    ((xs++ys).map fun v => ((v-x).natAbs:Int)).sum =
      (xs.length:Int)*x-xs.sum+ys.sum-(ys.length:Int)*x := by
  simp [List.map_append,sum_append_int,area_low xs x hx,area_high ys x hy]
  omega

def heights (H : Int) (hs : List Bool) : List Int :=
  match hs with
  | [] => []
  | h::rest =>
    let H' := H + (if h then 1 else 0)
    H' :: heights H' rest
theorem heights_lower (H : Int) (hs : List Bool) :
    ∀ x ∈ heights H hs, H≤x := by
  induction hs generalizing H with
  | nil => simp [heights]
  | cons h hs ih =>
    intro x hx
    simp only [heights,List.mem_cons] at hx
    have hd : H ≤ H+(if h then 1 else 0) := by cases h <;> simp <;> omega
    rcases hx with he|he
    · omega
    · exact Int.le_trans hd (ih _ x he)
theorem heights_ordered (H : Int) (hs : List Bool) :
    (heights H hs).Pairwise (· ≤ ·) := by
  induction hs generalizing H with
  | nil => simp [heights]
  | cons h hs ih =>
    simp only [heights,List.pairwise_cons]
    exact ⟨heights_lower _ hs, ih _⟩
theorem whiteArea_eq (x H : Int) (hs : List Bool) :
    whiteArea x H hs = ((heights H hs).map fun v => ((v-x).natAbs:Int)).sum := by
  induction hs generalizing H with
  | nil => simp [heights,whiteArea]
  | cons h hs ih =>
    simp only [heights,whiteArea,List.map_cons,List.sum_cons]
    rw [ih]
    omega
theorem blackArea_eq (x H : Int) (hs : List Bool) :
    blackArea x H hs = ((heights H (hs.map (!·))).map fun v => ((v-x).natAbs:Int)).sum := by
  induction hs generalizing H with
  | nil => simp [heights,blackArea]
  | cons h hs ih =>
    cases h <;> simp [heights,blackArea,ih]
theorem threshold_low (x : Int) (xs : List Int) :
    ∀ v ∈ xs.takeWhile (fun v => decide (v≤x)), v ≤ x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases h : a≤x
    · simp only [List.takeWhile_cons,decide_eq_true_eq,h,if_true,List.mem_cons]
      intro v hv
      rcases hv with he|he
      · omega
      · exact ih v he
    · simp [List.takeWhile_cons,h]
theorem threshold_high (x : Int) (xs : List Int) (hs : xs.Pairwise (·≤·)) :
    ∀ v ∈ xs.dropWhile (fun v => decide (v≤x)), x ≤ v := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hp := List.pairwise_cons.mp hs
    by_cases h : a≤x
    · simpa [List.dropWhile_cons,h] using ih hp.2
    · simp only [List.dropWhile_cons,decide_eq_true_eq,h,if_false,List.mem_cons]
      intro v hv
      rcases hv with he|he
      · omega
      · exact Int.le_trans (by omega) (hp.1 v he)
def areaFast (x : Int) (xs : List Int) : Int :=
  let lo := xs.takeWhile (fun v => decide (v≤x))
  let hi := xs.dropWhile (fun v => decide (v≤x))
  (lo.length:Int)*x-lo.sum+hi.sum-(hi.length:Int)*x
theorem areaFast_correct (x : Int) (xs : List Int) (hs : xs.Pairwise (·≤·)) :
    ((xs.map fun v => ((v-x).natAbs:Int))).sum = areaFast x xs := by
  have hf := heights_area (xs.takeWhile (fun v => decide (v≤x))) (xs.dropWhile (fun v => decide (v≤x))) x
    (threshold_low x xs) (threshold_high x xs hs)
  rw [List.takeWhile_append_dropWhile] at hf
  exact hf
def chainFee (a b l : Int) (hs : List Bool) : Int :=
  let d := min a.toNat hs.length
  let xs := hs.take d
  let ys := hs.drop d
  (hs.length:Int)*l+(d:Int)*a-(d:Int)*((d:Int)+1)/2 +
   areaFast b (heights 0 xs) + areaFast (a-b) (heights ((d:Int)-countTrue xs) (ys.map (!·)))
theorem chainFee_correct (a b l : Int) (hs : List Bool) (ha : 0 ≤ a) :
    zeros a b l 0 0 hs = chainFee a b l hs := by
  let d := min a.toNat hs.length
  have hd : d ≤ hs.length := by dsimp [d]; omega
  have hdl : ((hs.take d).length:Int) = d := by rw [List.length_take]; omega
  have hda : (d:Int) ≤ a := by dsimp [d]; omega
  have htail : hs.drop d = [] ∨ a = ((hs.take d).length:Int) := by
    by_cases h : a.toNat ≤ hs.length
    · right
      rw [hdl]
      dsimp [d]
      omega
    · left
      have he : d=hs.length := by dsimp [d]; omega
      simp [he]
  have hf := zeros_split a b l (hs.take d) (hs.drop d) (by omega) htail
  rw [List.take_append_drop,hdl] at hf
  rw [whiteArea_eq,blackArea_eq, areaFast_correct _ _ (heights_ordered _ _),
      areaFast_correct _ _ (heights_ordered _ _)] at hf
  have hl : (d:Int)+((hs.drop d).length:Int) = hs.length := by rw [List.length_drop]; omega
  rw [hl] at hf
  exact hf
theorem chain_fast_budget_iff (a b l c : Int) (ha:0≤a) (hb:0≤b) (hs : List Bool) (Y : Nat) (hy : Y≤hs.length) (B : Int) :
   (∃ ys : List Bool, ys.length = hs.length ∧ countTrue ys = (Y:Int) ∧
      (run ⟨a,l,b,c⟩ hs ys).cost ≤ B) ↔
   c + chainFee a b l hs + (Y:Int)*((Y:Int)+1)/2 ≤ B := by
  rw [← chainFee_correct a b l hs ha]
  exact ordinary_chain_iff a b l c ha hb hs Y hy B

def Convex (f : Int → Int) : Prop :=
  ∀ x y, x≤y → f (x+1)-f x ≤ f (y+1)-f y
theorem convex_interval (f : Int → Int) (hc : Convex f) (u v : Int) (huv : u ≤ v) (d : Nat) :
    f (u+(d:Int))-f u ≤ f (v+(d:Int))-f v := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := hc (u+(d:Int)) (v+(d:Int)) (by omega)
    simp only [Int.natCast_succ,← Int.add_assoc]
    omega
theorem convex_monge (f : Int → Int) (hc : Convex f)
    (x y s t c e : Int) (hxy:x≤y) (hst:s≤t) :
    (c+f (x-s))+(e+f (y-t)) ≤ (e+f (x-t))+(c+f (y-s)) := by
  let d := (y-x).toNat
  have hd : (d:Int)=y-x := by dsimp [d]; omega
  have hi := convex_interval f hc (x-t) (x-s) (by omega) d
  rw [hd] at hi
  have he : x-t+(y-x)=y-t := by omega
  have hf : x-s+(y-x)=y-s := by omega
  rw [he,hf] at hi
  omega
def Monge (M : Nat→Nat→Int) : Prop :=
  ∀ i j p q, i≤j → p≤q → M i p+M j q≤M i q+M j p
theorem residualMonge (M : Nat→Nat→Int) (hM : Monge M) (lo : Nat→Int) :
    Monge (fun i j => M i j-lo i) := by
  intro i j p q hi hp
  dsimp only
  have h := hM i j p q hi hp
  omega
-- If residual R is Monge and every row has minimum zero, a column's
-- sublevel set is an interval. The only assumptions are the true Monge law
-- and a zero witness at the intermediate row; no sign/difference oracle.
theorem residual_interval (R : Nat→Nat→Int) (hR : Monge R)
    (hn : ∀ i j,R i j≥0) (i j k p q d : Nat)
    (hij:i≤j) (hjk:j≤k)
    (hi:R i p≤d) (hk:R k p≤d) (hzero:R j q=0) :
    R j p≤d := by
  by_cases hqp:q≤p
  · have h := hR i j q p hij hqp
    have h' := hn i q
    omega
  · have h := hR j k p q hjk (by omega)
    have h' := hn k q
    omega
-- Equal minimum residual class implies monotonic interval endpoints.
-- Left-end order: take lower-minimum witness for p after left boundary of q.
theorem residual_left_order (R : Nat→Nat→Int) (hR : Monge R)
    (i j p q : Nat) (hij:i≤j) (hpq:p≤q) (H D : Int)
    (h1:R i p>D) (h2:R i q≤D) (h3:R j p=H) (h4:H≤R j q) :
    False := by
  have h := hR i j p q hij hpq
  omega
theorem residual_right_order (R : Nat→Nat→Int) (hR : Monge R)
    (i j p q : Nat) (hij:i≤j) (hpq:p≤q) (H D : Int)
    (h1:R i p≥H) (h2:R i q=H) (h3:R j p≤D) (h4:R j q>D) :
    False := by
  have h := hR i j p q hij hpq
  omega

end AFKernels
namespace AFKernelBridge
open P2775Temporal.Scan
abbrev AState := P2775Temporal.AFBridge.State
open P2775Temporal.AFBridge in
def Ordinary (r : Layer) : Prop := r.canStop=0 ∧ r.side=[] ∧ r.terminal=false
def pack (s : AFKernels.State) : AState := ⟨s.a,s.l,s.b⟩
def liftState (s : AState) (c : Int) : AFKernels.State := ⟨s.a,s.l,s.b,c⟩
open P2775Temporal.AFBridge
theorem pack_from (s : AState) (c : Int) : pack (liftState s c)=s := by cases s; rfl
theorem from_pack (s : AFKernels.State) : liftState (pack s) s.cost=s := by cases s; rfl
def chosen (y : Bool) : Pick := ⟨0,0,0,0,y.toNat⟩
theorem ordinary_pick (r : Layer) (t : AState) (h : Ordinary r) (hv : Valid t) (y : Bool) :
    LegalAF r t (chosen y) (greedy r t (chosen y)) := by
  obtain ⟨h1,h2,h3⟩ := h
  obtain ⟨ha,hl,hb⟩ := hv
  refine ⟨by exact ⟨ha,hl,hb⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [chosen,greedy,h1,h2,h3,Int.min_def]
  all_goals first | (cases y <;> decide) | repeat' first | omega | split
theorem ordinary_match (r : Layer) (s : AFKernels.State) (p : Pick)
    (h : Ordinary r) (g : LegalAF r (pack s) p (greedy r (pack s) p)) :
    let z := AFKernels.step s r.realHole (p.y==1)
    pack z = out r (pack s) p (greedy r (pack s) p) ∧
    z.cost = s.cost + (fee r p (greedy r (pack s) p):Int)+cut (pack z) := by
  obtain ⟨h1,h2,h3⟩ := h
  have hm : p.m=0 := by have hc := g.capacity; rw [h2] at hc; simp at hc; omega
  have hz : p.stop=0 := by have hc := g.parking; omega
  have hy : p.y≤1 := by have hc := g.release; omega
  have hyy : ((if p.y==1 then (1:Int) else 0))=p.y := by
    by_cases hy' : p.y=1 <;> simp [hy'] <;> omega
  have hh : ((if r.realHole then (1:Int) else 0))=(r.realHole.toNat:Int) := by cases r.realHole <;> rfl
  have hy2 : p.y≠2 := by omega
  dsimp only
  simp [AFKernels.step,AFKernels.raw,AFKernels.use,AFKernels.pos,pack,P2775Temporal.AFBridge.cut,P2775Temporal.AFBridge.out,greedy,balance,fee,h1,h2,h3,hm,hz,hy2,hyy,hh]
  constructor
  · congr 1 <;> omega
  · omega
theorem prefix_forward (rs tail : List Layer) (hr : ∀ r ∈ rs, Ordinary r)
    (s : AFKernels.State) (n : Int)
    (g : GreedyRun (pack s) (rs++tail) n) :
    ∃ ys m, ys.length=rs.length ∧
      GreedyRun (pack (AFKernels.run s (rs.map Layer.realHole) ys)) tail m ∧
      n=(AFKernels.run s (rs.map Layer.realHole) ys).cost-s.cost+m := by
  induction rs generalizing s n with
  | nil => exact ⟨[], n, rfl, by simpa [AFKernels.run] using g, by simp [AFKernels.run]⟩
  | cons r rs ih =>
    simp only [List.cons_append] at g
    cases g with
    | @cons _ _ p _ m legal next =>
      have hOrd := hr r (by simp)
      obtain ⟨hm, hc⟩ := ordinary_match r s p hOrd legal
      let v := AFKernels.step s r.realHole (p.y==1)
      change pack v = _ at hm
      rw [← hm] at next
      obtain ⟨ys,k,hy,hk,he⟩ := ih (fun u hu => hr u (by simp [hu])) v m next
      refine ⟨(p.y==1)::ys,k,by simp [hy],?_,?_⟩
      · simpa [AFKernels.run,v] using hk
      · simp only [List.map_cons,AFKernels.run]
        change (fee r p (greedy r (pack s) p):Int)+P2775Temporal.AFBridge.cut _ + m =
          (AFKernels.run v (rs.map Layer.realHole) ys).cost-s.cost+k
        rw [← hm]
        change v.cost=s.cost+(fee r p (greedy r (pack s) p):Int)+P2775Temporal.AFBridge.cut (pack v) at hc
        omega
theorem prefix_reverse (rs tail : List Layer) (hr : ∀ r ∈ rs, Ordinary r)
    (s : AFKernels.State) (hv : Valid (pack s)) (ys : List Bool) (hy : ys.length=rs.length) (m : Int)
    (g : GreedyRun (pack (AFKernels.run s (rs.map Layer.realHole) ys)) tail m) :
    GreedyRun (pack s) (rs++tail) ((AFKernels.run s (rs.map Layer.realHole) ys).cost-s.cost+m) := by
  induction rs generalizing s ys with
  | nil =>
    cases ys <;> simp_all [AFKernels.run]
  | cons r rs ih =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      have hOrd := hr r (by simp)
      have hl := ordinary_pick r (pack s) hOrd hv y
      have he : ((chosen y).y==1)=y := by cases y <;> rfl
      have hh := ordinary_match r s (chosen y) hOrd hl
      simp only [he] at hh
      obtain ⟨he,hc⟩ := hh
      let v := AFKernels.step s r.realHole y
      change pack v = _ at he
      have hv' : Valid (pack v) := by rw [he]; exact out_valid hl
      have ht := ih (fun u hu => hr u (by simp [hu])) v hv' ys (by simpa using hy) (by simpa [AFKernels.run,v] using g)
      rw [he] at ht
      have g' := GreedyRun.cons hl ht
      simp only [List.cons_append,List.map_cons, AFKernels.run]
      change GreedyRun (pack s) (r::(rs++tail)) ((AFKernels.run v (rs.map Layer.realHole) ys).cost-s.cost+m)
      have hcost : (fee r (chosen y) (greedy r (pack s) (chosen y)):Int)+P2775Temporal.AFBridge.cut (P2775Temporal.AFBridge.out r (pack s) (chosen y) (greedy r (pack s) (chosen y)))+((AFKernels.run v (rs.map Layer.realHole) ys).cost-v.cost+m) = ((AFKernels.run v (rs.map Layer.realHole) ys).cost-s.cost+m) := by
        rw [←he]
        change v.cost=s.cost+(fee r (chosen y) (greedy r (pack s) (chosen y)):Int)+P2775Temporal.AFBridge.cut (pack v) at hc
        omega
      rw [hcost] at g'
      exact g'
def batchOut (t : AState) (hs : List Bool) (Y : Nat) : AState :=
    ⟨AFKernels.avail t.a t.b (hs.length:Int) (AFKernels.countTrue hs),
     t.l+Y,AFKernels.debt t.a t.b (hs.length:Int) (AFKernels.countTrue hs)⟩
def batchCost (t : AState) (hs : List Bool) (Y : Nat) : Int :=
    AFKernels.chainFee t.a t.b t.l hs + (Y:Int)*((Y:Int)+1)/2
theorem batch_state_cost (t : AState) (hv:Valid t) (hs ys : List Bool) (hl:hs.length=ys.length)
    (Y : Nat) (hY:AFKernels.countTrue ys=(Y:Int)) :
    pack (AFKernels.run (liftState t 0) hs ys) = batchOut t hs Y ∧
    batchCost t hs Y ≤ (AFKernels.run (liftState t 0) hs ys).cost := by
  obtain ⟨ha,hl',hb⟩ := hv
  have he := AFKernels.closed_initial t.a t.b t.l 0 ha hb hs ys hl
  change AFKernels.run (liftState t 0) hs ys = _ at he
  rw [he,hY,AFKernels.chainFee_correct _ _ _ _ ha]
  constructor
  · rfl
  · simp only [batchCost]
    have h := AFKernels.releaseArea_bound ys
    rw [hY] at h
    omega
theorem batch_realize (t : AState) (hv:Valid t) (hs : List Bool) (Y : Nat) (hY:Y≤hs.length) :
    pack (AFKernels.run (liftState t 0) hs (AFKernels.lastReleases hs.length Y)) = batchOut t hs Y ∧
    (AFKernels.run (liftState t 0) hs (AFKernels.lastReleases hs.length Y)).cost=batchCost t hs Y := by
  obtain ⟨ha,hl',hb⟩ := hv
  have hh := AFKernels.lastReleases_spec hs.length Y hY
  have he := AFKernels.closed_initial t.a t.b t.l 0 ha hb hs (AFKernels.lastReleases hs.length Y) hh.1.symm
  change AFKernels.run (liftState t 0) hs _ = _ at he
  rw [he,hh.2.1,AFKernels.chainFee_correct _ _ _ _ ha]
  constructor
  · rfl
  · simp only [batchCost]
    omega
theorem greedy_chain_batch_iff (rs tail : List Layer) (hr : ∀ r ∈ rs, Ordinary r)
    (t : AState) (hv : Valid t) (B : Int) :
    (∃ n≤B, GreedyRun t (rs++tail) n) ↔
    (∃ Y : Nat, Y≤rs.length ∧ ∃ m,
      batchCost t (rs.map Layer.realHole) Y + m≤B ∧
      GreedyRun (batchOut t (rs.map Layer.realHole) Y) tail m) := by
  constructor
  · rintro ⟨n,hB,hg⟩
    have h : GreedyRun (pack (liftState t 0)) (rs++tail) n := by simpa [pack_from] using hg
    obtain ⟨ys,m,hy,hm,hn⟩ := prefix_forward rs tail hr (liftState t 0) n h
    let Y := (AFKernels.countTrue ys).toNat
    have hcount := AFKernels.countTrue_bound ys
    have hY : AFKernels.countTrue ys=(Y:Int) := by dsimp [Y]; omega
    have hlen : Y≤rs.length := by omega
    have he := batch_state_cost t hv (rs.map Layer.realHole) ys (by simpa using hy.symm) Y hY
    refine ⟨Y,hlen,m,?_,?_⟩
    · have hn' : n = (AFKernels.run (liftState t 0) (rs.map Layer.realHole) ys).cost + m := by simpa [liftState] using hn
      omega
    · rwa [he.1] at hm
  · rintro ⟨Y,hY,m,hB,hm⟩
    let hs := rs.map Layer.realHole
    have hy : Y≤hs.length := by simpa [hs] using hY
    have he := batch_realize t hv hs Y hy
    have hrun : GreedyRun (pack (AFKernels.run (liftState t 0) hs (AFKernels.lastReleases hs.length Y))) tail m := by rwa [he.1]
    have hl : (AFKernels.lastReleases hs.length Y).length=rs.length := by
      rw [(AFKernels.lastReleases_spec hs.length Y hy).1]
      simp [hs]
    have h := prefix_reverse rs tail hr (liftState t 0) (by simpa [pack_from] using hv) _ hl m hrun
    have h' : GreedyRun t (rs++tail) (batchCost t hs Y+m) := by
      change GreedyRun (pack (liftState t 0)) (rs++tail) ((AFKernels.run (liftState t 0) hs (AFKernels.lastReleases hs.length Y)).cost-(liftState t 0).cost+m) at h
      rw [show (liftState t 0).cost=0 from rfl,Int.sub_zero,he.2,pack_from] at h
      exact h
    exact ⟨batchCost t hs Y+m,hB,h'⟩
end AFKernelBridge



#print axioms AFKernels.ordinary_avail
#print axioms AFKernels.ordinary_debt
#print axioms AFKernels.countTrue_bound
#print axioms AFKernels.cut_fee
#print axioms AFKernels.zeros_shift
#print axioms AFKernels.run_closed_general
#print axioms AFKernels.releaseArea_bound
#print axioms AFKernels.true_count
#print axioms AFKernels.true_area
#print axioms AFKernels.append_false_count
#print axioms AFKernels.append_false_area
#print axioms AFKernels.lastReleases_spec
#print axioms AFKernels.lastReleases_optimal
#print axioms AFKernels.closed_initial
#print axioms AFKernels.ordinary_chain_iff
#print axioms AFKernels.zeros_left
#print axioms AFKernels.zeros_right
#print axioms AFKernels.zeros_append
#print axioms AFKernels.zeros_split
#print axioms AFKernels.area_low
#print axioms AFKernels.area_high
#print axioms AFKernels.sum_append_int
#print axioms AFKernels.heights_area
#print axioms AFKernels.heights_lower
#print axioms AFKernels.heights_ordered
#print axioms AFKernels.whiteArea_eq
#print axioms AFKernels.blackArea_eq
#print axioms AFKernels.threshold_low
#print axioms AFKernels.threshold_high
#print axioms AFKernels.areaFast_correct
#print axioms AFKernels.chainFee_correct
#print axioms AFKernels.chain_fast_budget_iff
#print axioms AFKernels.convex_interval
#print axioms AFKernels.convex_monge
#print axioms AFKernels.residualMonge
#print axioms AFKernels.residual_interval
#print axioms AFKernels.residual_left_order
#print axioms AFKernels.residual_right_order
#print axioms AFKernelBridge.pack_from
#print axioms AFKernelBridge.from_pack
#print axioms AFKernelBridge.ordinary_pick
#print axioms AFKernelBridge.ordinary_match
#print axioms AFKernelBridge.prefix_forward
#print axioms AFKernelBridge.prefix_reverse
#print axioms AFKernelBridge.batch_state_cost
#print axioms AFKernelBridge.batch_realize
#print axioms AFKernelBridge.greedy_chain_batch_iff
