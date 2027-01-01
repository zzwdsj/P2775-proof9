import AFOrdinaryCostRange
import AFChainKernel
namespace P2775Temporal.AFBridge

def triNat (j : Nat) := j*(j+1)/2

theorem triangle_bound (d a : Nat) (h:d≤a) : triNat d≤d*a := by
  unfold triNat
  by_cases e:d=0
  · simp [e]
  · have s:d+1≤2*a := by omega
    have q:=Nat.mul_le_mul_left d s
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm 2 (d*a)]
    simpa [Nat.mul_assoc,Nat.mul_comm 2 a] using q

def chainWhite (rs : List Bool) (j : Nat) := (rs.take j).countP id

def chainD (v : Label) (rs : List Bool) := min rs.length v.v.a.toNat

def chainTerm (v : Label) (rs : List Bool) (j : Nat) : Nat :=
  if j≤chainD v rs then (v.v.b-(chainWhite rs j:Int)).natAbs
  else ((j:Int)-chainWhite rs j-v.v.a+v.v.b).natAbs

def chainArea (v : Label) (rs : List Bool) : Nat :=
  ((List.range' 1 rs.length).map (chainTerm v rs)).sum

def chainPrepFee (v : Label) (rs : List Bool) : Int :=
  v.c+(rs.length:Int)*v.v.l+(chainD v rs:Int)*v.v.a-(triNat (chainD v rs):Int)+chainArea v rs

theorem chain_white_bound (rs : List Bool) (j : Nat) : chainWhite rs j≤j := by
  exact Nat.le_trans List.countP_le_length (by simp [chainWhite];omega)

theorem int_abs_bound (z : Int) (b : Nat) (lo:-(b:Int)≤z) (hi:z≤(b:Int)) : z.natAbs≤b := by
  omega

theorem chain_term_bound (n : Nat) (v : Label) (rs : List Bool) (j : Nat)
    (valid:Valid v.v) (kcap:key v.v≤(n:Int)) (bcap:v.v.b≤(n:Int)) (rn:rs.length≤n)
    (jm:j≤rs.length) : chainTerm v rs j≤2*n := by
  obtain ⟨a,l,b⟩:=valid
  unfold key at kcap
  have w:=chain_white_bound rs j
  unfold chainTerm
  split <;> apply int_abs_bound <;> omega

theorem chain_area_bound (n : Nat) (v : Label) (rs : List Bool)
    (valid:Valid v.v) (kcap:key v.v≤(n:Int)) (bcap:v.v.b≤(n:Int)) (rn:rs.length≤n) :
    chainArea v rs≤2*n*rs.length := by
  unfold chainArea
  have e:=map_sum_mono (List.range' 1 rs.length) (chainTerm v rs) (fun _=>2*n)
    (fun j m=>by
      obtain ⟨i,im,eq⟩:=List.mem_range'.mp m
      simp at eq
      exact chain_term_bound n v rs j valid kcap bcap rn (by omega))
  rw [sum_const,List.length_range'] at e
  exact e

theorem chain_prep_bound (n : Nat) (v : Label) (rs : List Bool)
    (valid:Valid v.v) (kcap:key v.v≤(n:Int)) (bcap:v.v.b≤(n:Int)) (rn:rs.length≤n) :
    v.c≤chainPrepFee v rs ∧ chainPrepFee v rs≤v.c+4*(n:Int)*rs.length := by
  obtain ⟨a,l,b⟩:=valid
  unfold key at kcap
  let d:=chainD v rs
  have dr:d≤rs.length := Nat.min_le_left _ _
  have da:d≤v.v.a.toNat := Nat.min_le_right _ _
  have av: (v.v.a.toNat:Int)=v.v.a := Int.toNat_of_nonneg a
  have t:=triangle_bound d v.v.a.toNat da
  have te:(triNat d:Int)≤(d:Int)*v.v.a := by
    have q:Int.ofNat (triNat d)≤Int.ofNat (d*v.v.a.toNat):=Int.ofNat_le.mpr t
    change (triNat d:Int)≤((d*v.v.a.toNat:Nat):Int) at q
    rw [Int.natCast_mul,av] at q
    exact q
  have e:=chain_area_bound n v rs ⟨a,l,b⟩ kcap bcap rn
  have ac:v.v.a≤(n:Int):=by omega
  have lc:v.v.l≤(n:Int):=by omega
  have dn:0≤(d:Int):=by omega
  have rl:0≤(rs.length:Int)*v.v.l := Int.mul_nonneg (by omega) l
  have da0:0≤(d:Int)*v.v.a := Int.mul_nonneg dn a
  have rL:(rs.length:Int)*v.v.l≤(rs.length:Int)*n := Int.mul_le_mul_of_nonneg_left lc (by omega)
  have dA:(d:Int)*v.v.a≤(rs.length:Int)*n := Int.le_trans
      (Int.mul_le_mul_of_nonneg_left ac dn) (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))
  have ec:(chainArea v rs:Int)≤((2*n*rs.length:Nat):Int) := Int.ofNat_le.mpr e
  rw [Int.natCast_mul,Int.natCast_mul] at ec
  change (chainArea v rs:Int)≤2*(n:Int)*rs.length at ec
  have er:(rs.length:Int)*n=(n:Int)*rs.length:=Int.mul_comm _ _
  have e4:4*(n:Int)*rs.length=2*((n:Int)*rs.length)+2*((n:Int)*rs.length):=by
    rw [Int.mul_assoc];omega
  have e2:2*(n:Int)*rs.length=2*((n:Int)*rs.length):=Int.mul_assoc _ _ _
  change v.c≤v.c+(rs.length:Int)*v.v.l+(d:Int)*v.v.a-(triNat d:Int)+chainArea v rs ∧
    v.c+(rs.length:Int)*v.v.l+(d:Int)*v.v.a-(triNat d:Int)+chainArea v rs≤v.c+4*(n:Int)*rs.length
  omega

#print axioms triangle_bound
#print axioms chain_white_bound
#print axioms chain_term_bound
#print axioms chain_area_bound
#print axioms chain_prep_bound

theorem zeros_all_cost_bound (n : Nat) (a b l j H : Int) (rs : List Bool)
    (ha:0≤a) (hb:0≤b) (hl:0≤l) (ak:a+l≤(n:Int)) (bc:b≤(n:Int))
    (hj:0≤j) (hh:0≤H ∧ H≤j) (rn:j+(rs.length:Int)≤(n:Int)) :
    0≤AFKernels.zeros a b l j H rs ∧ AFKernels.zeros a b l j H rs≤3*(n:Int)*rs.length := by
  induction rs generalizing j H with
  | nil=>simp [AFKernels.zeros]
  | cons h rs ih=>
    let w:Int:=if h then 1 else 0
    have w0:0≤w:=by unfold w;split<;>omega
    have w1:w≤1:=by unfold w;split<;>omega
    have e:=ih (j+1) (H+w) (by omega) (by omega)
      (by simp at rn;omega)
    let B:=AFKernels.baseAvail a (j+1)
    let Z:=AFKernels.signedDebt a b (j+1) (H+w)
    have Bl:0≤B ∧ B≤a := by unfold B AFKernels.baseAvail AFKernels.pos;omega
    have Zl:-(2*(n:Int))≤Z ∧ Z≤2*n := by
      unfold Z AFKernels.signedDebt AFKernels.pos
      simp at rn
      omega
    have abs: (Z.natAbs:Int)≤2*n:=by omega
    change 0≤B+l+(Z.natAbs:Int)+AFKernels.zeros a b l (j+1) (H+w) rs ∧
      B+l+(Z.natAbs:Int)+AFKernels.zeros a b l (j+1) (H+w) rs≤3*(n:Int)*((rs.length:Nat)+1)
    rw [Int.mul_add,Int.mul_one]
    omega

def actualChainFee (v : Label) (rs : List Bool) := v.c+AFKernels.chainFee v.v.a v.v.b v.v.l rs

theorem actual_chain_fee_bound (n : Nat) (v : Label) (rs : List Bool)
    (valid:Valid v.v) (kcap:key v.v≤(n:Int)) (bcap:v.v.b≤(n:Int)) (rn:rs.length≤n) :
    v.c≤actualChainFee v rs ∧ actualChainFee v rs≤v.c+3*(n:Int)*rs.length := by
  have e:=zeros_all_cost_bound n v.v.a v.v.b v.v.l 0 0 rs valid.1 valid.2.2 valid.2.1 kcap bcap (by omega) (by omega) (by omega)
  rw [AFKernels.chainFee_correct v.v.a v.v.b v.v.l rs valid.1] at e
  unfold actualChainFee
  omega

theorem tri_nat_int_bound (n r : Nat) (q : Int) (hr:r≤n) (ql:0≤q) (qr:q≤(r:Int)) :
    0≤q*(q+1)/2 ∧ q*(q+1)/2≤(n:Int)*r := by
  let d:=q.toNat
  have dq:(d:Int)=q:=Int.toNat_of_nonneg ql
  have h:d≤r:=by omega
  have a:=triangle_bound d n (by omega)
  have b:=Nat.mul_le_mul_right n h
  have c:triNat d≤r*n:=Nat.le_trans a b
  have p:(triNat d:Int)≤(r:Int)*n:=by exact_mod_cast c
  have eq:(triNat d:Int)=q*(q+1)/2 := by
    unfold triNat
    rw [Int.ofNat_ediv,Int.natCast_mul,Int.natCast_add,dq]
    rfl
  rw [←eq]
  have e:(r:Int)*n=(n:Int)*r:=Int.mul_comm _ _
  omega

#print axioms zeros_all_cost_bound
#print axioms actual_chain_fee_bound
#print axioms tri_nat_int_bound

end P2775Temporal.AFBridge