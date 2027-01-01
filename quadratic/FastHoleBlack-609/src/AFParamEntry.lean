import AFParamCharge
import StaticPoolBounds
import AFEntryWork
namespace AFParamEntry
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open StaticPoolBounds AFParamCharge
variable {T:RootedTree} {s:Nat} {A:Holes}

theorem child_weight_positive {u y:Nat} (vu:T.valid u) (vy:T.valid y)
    (cy:Child T.par T.root u y) :
    1≤T.vertices.countP (limb T u y) := by
  have e : T.cutTree.edge u y := rooted_edge_to_cut T ⟨vu,vy,.inr cy⟩
  have my : limb T u y y=true := limb_true.mpr (branch_self e.2.2)
  exact List.countP_pos_iff.mpr ⟨y,vy,my⟩

theorem seed_positive (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root)
    (z:Seed) (m:z∈afSeeds G s) : 1≤Scan.Phys.weight T s z := by
  rw [afSeeds_eq G vs ns] at m
  cases (G.cover vs ns z).mp m with
  | child vy _ cy => exact child_weight_positive vs vy cy
  | probe vy _ _ cy => exact child_weight_positive vs vy cy
  | @deep l u y a r d _ cy w _ =>
    have vv := P2775Tree.Walk.valid_vertices w vs
    have vu := vv u (by simp)
    have vy := vv y (by simp)
    exact child_weight_positive vu vy cy

theorem seeds_count (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) :
    (afSeeds G s).length≤3*T.vertices.length := by
  have q:=map_sum_mono (afSeeds G s) (fun _=>1) (Scan.Phys.weight T s)
    (seed_positive G vs ns)
  rw [sum_const] at q
  simp only [Nat.one_mul] at q
  exact Nat.le_trans q (seed_weight_general G vs ns)

theorem seed_plus_mass (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) :
    ((afSeeds G s).map fun z=>Scan.Phys.weight T s z+1).sum≤6*T.vertices.length := by
  rw [map_sum_add,sum_const]
  simp only [Nat.one_mul]
  have a:=seed_weight_general G vs ns
  have b:=seeds_count G vs ns
  omega

-- One complement window family excluding a single actual child arm.
-- All three rank bounds are the exact R23 static formulas.
structure ArmWindow where
  seed : Seed
  pool : StaticPoolBounds.Pool
  white : List (Nat×Nat)
  black : List (Nat×Nat)
  removed : Nat

def ArmWindow.good (a:ArmWindow) (x:Nat×Nat) := x.1!=a.removed
def ArmWindow.charge (a:ArmWindow) :=
  buildWork a.good a.white (Hlo a.pool) (Hhi a.pool)+
  buildWork a.good a.black (Wlo a.pool) (Whi a.pool)+
  buildWork a.good a.black 0 (Tophi a.pool)

def ArmWindow.ok (T:RootedTree) (s C:Nat) (a:ArmWindow) :=
  StaticPoolBounds.Valid a.pool ∧
  (a.white.filter a.good).length=a.pool.nh ∧ (a.black.filter a.good).length=a.pool.nw ∧
  rejected a.good a.white+rejected a.good a.black≤Scan.Phys.weight T s a.seed ∧
  a.pool.mhi-a.pool.mlo≤Scan.Phys.weight T s a.seed ∧ a.pool.cap≤C+2

theorem arm_window_bill (C:Nat) (a:ArmWindow) (ok:a.ok T s C) :
    a.charge≤8*Scan.Phys.weight T s a.seed+4*C+14 := by
  obtain ⟨valid,hw,hb,rej,range,cap⟩ := ok
  have q:=StaticPoolBounds.three_window_work a.pool valid a.good a.white a.black hw hb
  unfold ArmWindow.charge
  omega

theorem all_arm_windows (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (C:Nat)
    (arms:List ArmWindow) (nd:(arms.map ArmWindow.seed).Nodup)
    (sub:∀ a∈arms,a.seed∈afSeeds G s)
    (ok:∀ a∈arms,a.ok T s C) :
    (arms.map ArmWindow.charge).sum≤66*T.vertices.length+12*T.vertices.length*C := by
  classical
  have sub' : ∀ z∈arms.map ArmWindow.seed,z∈afSeeds G s := by
    intro z m
    obtain ⟨a,am,rfl⟩:=List.mem_map.mp m
    exact sub a am
  have n:=nodup_subset_le _ _ nd sub'
  rw [List.length_map] at n
  have w:=nodup_weight_subset _ _ (Scan.Phys.weight T s) nd sub'
  rw [List.map_map] at w
  simp only [Function.comp_def] at w
  have wh:=seed_weight_general G vs ns
  have nh:=seeds_count G vs ns
  have a:=map_sum_mono arms ArmWindow.charge (fun a=>8*Scan.Phys.weight T s a.seed+4*C+14)
    (fun a m=>arm_window_bill C a (ok a m))
  rw [map_sum_add,map_sum_add,map_sum_mul,sum_const,sum_const] at a
  have c:=Nat.mul_le_mul_left (4*C) (by omega : arms.length≤3*T.vertices.length)
  have x : 4*C*(3*T.vertices.length)=12*T.vertices.length*C := by rw [show 12=4*3 by decide]; ac_rfl
  rw [x] at c
  rw [Nat.mul_assoc 12] at c ⊢
  omega

-- The original carry scan has an outer fixed v up to min(C,w+1),
-- and for each v at most C+1 row requests and w arm-pointer decreases.
theorem limited_pointer (C w : Nat) :
    min C (w+1)*(C+w+1)≤2*(C+1)*(w+1) := by
  have a:=Nat.mul_le_mul_right (C+1) (Nat.min_le_right C (w+1))
  have b:=Nat.mul_le_mul_right w (Nat.min_le_left C (w+1))
  have q:=Nat.mul_le_mul (Nat.le_succ C) (Nat.le_succ w)
  calc
    _=min C (w+1)*(C+1)+min C (w+1)*w:=by rw [←Nat.mul_add]; congr 1; omega
    _≤(w+1)*(C+1)+C*w:=Nat.add_le_add a b
    _≤(C+1)*(w+1)+(C+1)*(w+1):=by
      rw [Nat.mul_comm (w+1) (C+1)]; exact Nat.add_le_add_left q _
    _=2*(C+1)*(w+1):=by rw [show 2*(C+1)*(w+1)=2*((C+1)*(w+1)) by ac_rfl];omega

theorem pointer_total (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (C:Nat) :
    ((afSeeds G s).map fun z=>min C (Scan.Phys.weight T s z+1)*
       (C+Scan.Phys.weight T s z+1)).sum≤12*T.vertices.length*(C+1) := by
  have q:=map_sum_mono (afSeeds G s) _ (fun z=>2*(C+1)*(Scan.Phys.weight T s z+1))
    (fun z _=>limited_pointer C _)
  rw [map_sum_mul] at q
  have m:=Nat.mul_le_mul_left (2*(C+1)) (seed_plus_mass G vs ns)
  exact Nat.le_trans q (by
    calc
      _≤2*(C+1)*(6*T.vertices.length):=m
      _=(2*6)*(T.vertices.length*(C+1)):=by ac_rfl
      _=_:=by simp [Nat.mul_assoc])

-- Phase-accounting proxy, kept separate from compiler execution.
-- Each actual role rebuilds Column only once; each child arm appears
-- once in arms (or tagged probe/child overcount); local m rows are
-- actualInputs. Constants overcharge a fixed number of list passes,
-- 25 role pairs, M+2 head vectors, and the triangular E array.
def staticEntryProxy (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (arms:List ArmWindow) :=
  200*T.vertices.length*(C+1)+
  100*((afSeeds G s).map fun z=>Scan.Phys.weight T s z+1).sum+
  (arms.map ArmWindow.charge).sum+
  1000*(C+1)*(actualInputs G s A).length+
  30*((afSeeds G s).map fun z=>min C (Scan.Phys.weight T s z+1)*
    (C+Scan.Phys.weight T s z+1)).sum+
  40*(C+1)*(C+1)

theorem static_entry_parameter (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root)
    (C:Nat) (cap:C≤T.vertices.length)
    (arms:List ArmWindow) (nd:(arms.map ArmWindow.seed).Nodup)
    (sub:∀ a∈arms,a.seed∈afSeeds G s)
    (ok:∀ a∈arms,a.ok T s C) :
    staticEntryProxy G s A C arms≤4500*((T.vertices.length+1)*(C+1)) := by
  let N:=T.vertices.length
  have a:=seed_plus_mass G vs ns
  have b:=all_arm_windows G vs ns C arms nd sub ok
  have c:=Nat.mul_le_mul_left (1000*(C+1)) (all_input_count G (A:=A) vs ns)
  have d:=pointer_total G vs ns C
  have c' : 1000*(C+1)*(actualInputs G s A).length≤3000*(N*(C+1)) := by
    calc
      _≤1000*(C+1)*(3*N):=c
      _=(1000*3)*(N*(C+1)):=by ac_rfl
      _=_:=rfl
  let U := (N+1)*(C+1)
  have n1 : N*(C+1)≤U := Nat.mul_le_mul_right _ (by omega)
  have n2 : N≤U := by
    have q : N≤N*(C+1) := by rw [Nat.mul_add]; omega
    exact Nat.le_trans q n1
  have n3 : N*C≤U := Nat.mul_le_mul (by omega) (by omega)
  have tri : (C+1)*(C+1)≤U := Nat.mul_le_mul_right (C+1) (by omega)
  have e1 : 200*N*(C+1)≤200*U := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ n1
  have e2 : 100*((afSeeds G s).map fun z=>Scan.Phys.weight T s z+1).sum≤600*U := by
    calc
      _≤100*(6*N):=Nat.mul_le_mul_left _ a
      _=600*N:=by rw [←Nat.mul_assoc]
      _≤600*U:=Nat.mul_le_mul_left _ n2
  have e3 : (arms.map ArmWindow.charge).sum≤78*U := by
    calc
      _≤66*N+12*N*C:=b
      _=66*N+12*(N*C):=by rw [Nat.mul_assoc]
      _≤66*U+12*U:=Nat.add_le_add (Nat.mul_le_mul_left _ n2) (Nat.mul_le_mul_left _ n3)
      _=78*U:=by omega
  have e4 : 1000*(C+1)*(actualInputs G s A).length≤3000*U := Nat.le_trans c' (Nat.mul_le_mul_left _ n1)
  have e5 : 30*((afSeeds G s).map fun z=>min C (Scan.Phys.weight T s z+1)*(C+Scan.Phys.weight T s z+1)).sum≤360*U := by
    calc
      _≤30*(12*N*(C+1)):=Nat.mul_le_mul_left _ d
      _=(30*12)*(N*(C+1)):=by ac_rfl
      _≤360*U:=Nat.mul_le_mul_left _ n1
  have e6 : 40*(C+1)*(C+1)≤40*U := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ tri
  unfold staticEntryProxy
  change 200*N*(C+1)+100*((afSeeds G s).map fun z=>Scan.Phys.weight T s z+1).sum+
    (arms.map ArmWindow.charge).sum+1000*(C+1)*(actualInputs G s A).length+
    30*((afSeeds G s).map fun z=>min C (Scan.Phys.weight T s z+1)*(C+Scan.Phys.weight T s z+1)).sum+
    40*(C+1)*(C+1)≤4500*U
  omega

#print axioms seed_positive
#print axioms seed_plus_mass
#print axioms all_arm_windows
#print axioms limited_pointer
#print axioms pointer_total
#print axioms static_entry_parameter
end AFParamEntry

