import AFWholeFastEntry
namespace P2775Temporal.AFBridge

structure SchedUnit where
  w : Nat
  T : Nat
  holes : Nat
deriving DecidableEq, Repr

structure SchedBlock where
  first : Nat
  last : Nat
  weight : Nat
deriving DecidableEq, Repr

structure ScheduleAcc where
  i : Nat
  start : Nat
  weight : Nat
  blocks : List SchedBlock
  natural : Nat
  artificial : Nat
  mass : Nat
deriving DecidableEq, Repr

def scheduleEmpty : ScheduleAcc := ⟨0,0,0,[],0,0,0⟩

def ScheduleAcc.cut (a : ScheduleAcc) : ScheduleAcc :=
  if a.start=a.i then a else
    {a with start:=a.i,weight:=0,blocks:=⟨a.start,a.i,a.weight⟩::a.blocks}

def ScheduleAcc.add (a : ScheduleAcc) (u : SchedUnit) : ScheduleAcc :=
  {a with i:=a.i+1,weight:=a.weight+u.w,mass:=a.mass+u.w}

def scheduleStep (K B : Nat) (a : ScheduleAcc) (u : SchedUnit) : ScheduleAcc :=
  if u.T+3*u.w≥K then
    let q:=a.cut.add u
    {q.cut with natural:=a.natural+1}
  else if a.weight+u.w>B then
    {a.cut.add u with artificial:=a.artificial+1}
  else a.add u

def scheduleRun (K B : Nat) (xs : List SchedUnit) :=
  (xs.foldl (scheduleStep K B) scheduleEmpty).cut

theorem cut_shape (a : ScheduleAcc) :
    a.cut.i=a.i ∧ a.cut.start≤a.cut.i ∧ a.cut.weight≤a.weight ∧
      a.cut.blocks.length≤a.blocks.length+1 ∧ a.cut.natural=a.natural ∧
      a.cut.artificial=a.artificial ∧ a.cut.mass=a.mass := by
  unfold ScheduleAcc.cut
  split <;> simp_all <;> omega

def scheduleInvariant (B : Nat) (a : ScheduleAcc) : Prop :=
  a.start≤a.i ∧ (a.start=a.i→a.weight=0) ∧
  B*a.artificial+a.weight≤2*a.mass ∧
  a.blocks.length≤2*a.natural+a.artificial

theorem schedule_empty_inv (B : Nat) : scheduleInvariant B scheduleEmpty := by
  simp [scheduleInvariant,scheduleEmpty]

theorem schedule_step_inv (K B : Nat) (a : ScheduleAcc) (u : SchedUnit)
    (h : scheduleInvariant B a) : scheduleInvariant B (scheduleStep K B a u) := by
  obtain ⟨si,zero,paid,blocks⟩ := h
  unfold scheduleInvariant scheduleStep ScheduleAcc.cut ScheduleAcc.add
  split
  · split <;> dsimp only <;> simp_all <;> omega
  · split
    · split <;> dsimp only <;> simp_all [Nat.mul_add] <;> omega
    · simp_all <;> omega

theorem schedule_state (K B : Nat) (xs : List SchedUnit) :
    scheduleInvariant B (xs.foldl (scheduleStep K B) scheduleEmpty) := by
  have go (a : ScheduleAcc) (h : scheduleInvariant B a) :
      scheduleInvariant B (xs.foldl (scheduleStep K B) a) := by
    induction xs generalizing a with
    | nil => exact h
    | cons u xs ih => exact ih _ (schedule_step_inv K B a u h)
  exact go _ (schedule_empty_inv B)

theorem schedule_fold_mass (K B : Nat) (xs : List SchedUnit) (a : ScheduleAcc) :
    (xs.foldl (scheduleStep K B) a).mass=a.mass+(xs.map SchedUnit.w).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons u xs ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    unfold scheduleStep ScheduleAcc.cut ScheduleAcc.add
    split <;> repeat' first | split | dsimp only | omega

theorem schedule_natural_step (K B : Nat) (a : ScheduleAcc) (u : SchedUnit) :
    (scheduleStep K B a u).natural=a.natural+(if u.T+3*u.w≥K then 1 else 0) := by
  unfold scheduleStep ScheduleAcc.cut ScheduleAcc.add
  split <;> repeat' first | split | dsimp only | omega

theorem schedule_natural_count (K B : Nat) (xs : List SchedUnit) (a : ScheduleAcc) :
    (xs.foldl (scheduleStep K B) a).natural=a.natural+xs.countP (fun u=>decide (u.T+3*u.w≥K)) := by
  induction xs generalizing a with
  | nil => simp
  | cons u xs ih =>
    rw [List.foldl_cons,ih,schedule_natural_step,List.countP_cons]
    split <;> simp_all <;> omega

theorem schedule_run_bounds (K B : Nat) (xs : List SchedUnit) :
    (scheduleRun K B xs).blocks.length≤2*xs.countP (fun u=>decide (u.T+3*u.w≥K))+
      (scheduleRun K B xs).artificial+1 ∧
    B*(scheduleRun K B xs).artificial≤2*(xs.map SchedUnit.w).sum := by
  have inv:=schedule_state K B xs
  have c:=cut_shape (xs.foldl (scheduleStep K B) scheduleEmpty)
  have e:=schedule_fold_mass K B xs scheduleEmpty
  have z:=schedule_natural_count K B xs scheduleEmpty
  unfold scheduleRun
  simp only [show scheduleEmpty.mass=0 from rfl,Nat.zero_add] at e
  simp only [show scheduleEmpty.natural=0 from rfl,Nat.zero_add] at z
  obtain ⟨_,_,paid,bl⟩:=inv
  rw [e] at paid
  rw [z] at bl
  rw [c.2.2.2.2.2.1]
  exact ⟨by omega,by omega⟩

#print axioms cut_shape
#print axioms schedule_step_inv
#print axioms schedule_state
#print axioms schedule_fold_mass
#print axioms schedule_natural_count
#print axioms schedule_run_bounds
inductive BlockPartition : Nat→List SchedBlock→Prop
  | nil : BlockPartition 0 []
  | next {first last w : Nat} {bs : List SchedBlock} :
      BlockPartition first bs → first<last→ BlockPartition last (⟨first,last,w⟩::bs)

def closedGood (B : Nat) (b : SchedBlock) := b.last=b.first+1 ∨ b.weight≤B

def structuralInv (B : Nat) (a : ScheduleAcc) :=
  BlockPartition a.start a.blocks ∧
  a.start≤a.i ∧ (a.start=a.i→a.weight=0) ∧
  ((a.blocks.map SchedBlock.weight).sum+a.weight=a.mass) ∧
  (∀ b∈a.blocks,closedGood B b) ∧ a.weight≤B

theorem cut_closed {B : Nat} {a : ScheduleAcc}
    (p : BlockPartition a.start a.blocks) (h : a.start≤a.i) (zero : a.start=a.i→a.weight=0)
    (mass : (a.blocks.map SchedBlock.weight).sum+a.weight=a.mass)
    (good : ∀ b∈a.blocks, closedGood B b)
    (openGood : a.i=a.start+1 ∨ a.weight≤B) :
    structuralInv B a.cut ∧ a.cut.start=a.i ∧ a.cut.weight=0 := by
  unfold ScheduleAcc.cut
  split
  · rename_i e
    have w := zero e
    exact ⟨⟨p,h,zero,mass,good,by omega⟩,e,w⟩
  · rename_i e
    have hh : a.start<a.i := by omega
    refine ⟨⟨BlockPartition.next p hh,Nat.le_refl _,by simp,?_,?_,by simp⟩,rfl,rfl⟩
    · simp
      omega
    · intro b m
      rcases List.mem_cons.mp m with rfl|h
      · exact openGood
      · exact good b h

theorem add_struct {B : Nat} {a : ScheduleAcc} {u : SchedUnit}
    (h : structuralInv B a) (cap : a.weight+u.w≤B) :
    structuralInv B (a.add u) := by
  obtain ⟨p,le,zero,mass,good,cap'⟩:=h
  unfold structuralInv ScheduleAcc.add
  dsimp only
  exact ⟨p,by omega,by omega,by omega,good,cap⟩

theorem cut_struct {B : Nat} {a : ScheduleAcc} (h : structuralInv B a) :
    structuralInv B a.cut ∧ a.cut.start=a.i ∧ a.cut.weight=0 := by
  obtain ⟨p,le,zero,mass,good,cap⟩:=h
  exact cut_closed p le zero mass good (Or.inr cap)

theorem cut_add_singleton {B : Nat} {a : ScheduleAcc} {u : SchedUnit}
    (h : structuralInv B a) (start : a.start=a.i) :
    structuralInv B (a.add u).cut := by
  obtain ⟨p,le,zero,mass,good,cap⟩:=h
  have e:=zero start
  let a':=a.add u
  have h1 : a'.start≤a'.i := by dsimp [a',ScheduleAcc.add]; omega
  have h2 : a'.start=a'.i→a'.weight=0 := by dsimp [a',ScheduleAcc.add]; omega
  have h3 : (a'.blocks.map SchedBlock.weight).sum+a'.weight=a'.mass := by dsimp [a',ScheduleAcc.add]; omega
  have h4 : a'.i=a'.start+1 := by dsimp [a',ScheduleAcc.add]; omega
  exact (cut_closed (a:=a') p h1 h2 h3 good (Or.inl h4)).1

theorem structur_step {K B : Nat} (kb : K≤B) (a : ScheduleAcc) (u : SchedUnit)
    (h : structuralInv B a) : structuralInv B (scheduleStep K B a u) := by
  unfold scheduleStep
  split
  · have c:=cut_struct h
    exact cut_add_singleton c.1 (by rw [c.2.1,cut_shape a |>.1])
  · rename_i small
    have ub : u.w≤B := by omega
    split
    · have c:=cut_struct h
      exact add_struct c.1 (by rw [c.2.2,Nat.zero_add]; exact ub)
    · rename_i no
      exact add_struct h (by omega)

theorem structural_empty (B : Nat) : structuralInv B scheduleEmpty := by
  exact ⟨BlockPartition.nil,by simp [scheduleEmpty],by simp [scheduleEmpty],
    by simp [scheduleEmpty],by simp [scheduleEmpty],by simp [scheduleEmpty]⟩

theorem structural_run {K B : Nat} (kb : K≤B) (xs : List SchedUnit) :
    structuralInv B (scheduleRun K B xs) ∧
      (scheduleRun K B xs).start=(scheduleRun K B xs).i ∧ (scheduleRun K B xs).weight=0 := by
  have go (a : ScheduleAcc) (h : structuralInv B a) :
      structuralInv B (xs.foldl (scheduleStep K B) a) := by
    induction xs generalizing a with
    | nil => exact h
    | cons u xs ih => exact ih _ (structur_step kb a u h)
  have q:=cut_struct (go _ (structural_empty B))
  unfold scheduleRun
  exact ⟨q.1,q.2.1.trans (cut_shape _).1.symm,q.2.2⟩

theorem schedule_pos_step (K B : Nat) (a : ScheduleAcc) (u : SchedUnit) :
    (scheduleStep K B a u).i=a.i+1 := by
  unfold scheduleStep ScheduleAcc.cut ScheduleAcc.add
  split <;> repeat' first | split | dsimp only | omega

theorem schedule_pos (K B : Nat) (xs : List SchedUnit) (a : ScheduleAcc) :
    (xs.foldl (scheduleStep K B) a).i=a.i+xs.length := by
  induction xs generalizing a with
  | nil => simp
  | cons u xs ih => rw [List.foldl_cons,ih,schedule_pos_step,List.length_cons]; omega

theorem schedule_partition {K B : Nat} (kb : K≤B) (xs : List SchedUnit) :
    BlockPartition xs.length (scheduleRun K B xs).blocks ∧
      ((scheduleRun K B xs).blocks.map SchedBlock.weight).sum=(xs.map SchedUnit.w).sum ∧
      (∀ b∈(scheduleRun K B xs).blocks, closedGood B b) := by
  obtain ⟨⟨p,le,zero,mass,good,cap⟩,eq,z⟩:=structural_run kb xs
  have e:=schedule_pos K B xs scheduleEmpty
  have m:=schedule_fold_mass K B xs scheduleEmpty
  have pos : (scheduleRun K B xs).i=xs.length := by
    change (xs.foldl (scheduleStep K B) scheduleEmpty).cut.i=_
    rw [(cut_shape _).1,e]
    simp [scheduleEmpty]
  have ms : (scheduleRun K B xs).mass=(xs.map SchedUnit.w).sum := by
    change (xs.foldl (scheduleStep K B) scheduleEmpty).cut.mass=_
    rw [(cut_shape _).2.2.2.2.2.2,m]
    simp [scheduleEmpty]
  rw [eq,pos] at p
  rw [z,ms,Nat.add_zero] at mass
  exact ⟨p,mass,good⟩

theorem partition_lengths {n : Nat} {bs : List SchedBlock} (h : BlockPartition n bs) :
    (bs.map (fun b=>b.last-b.first)).sum=n ∧ bs.length≤n := by
  induction h with
  | nil => simp
  | next h lt ih =>
    obtain ⟨sum,len⟩:=ih
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

#print axioms cut_closed
#print axioms structur_step
#print axioms structural_run
#print axioms schedule_partition
#print axioms partition_lengths
def windows (k : Nat) : List Nat→List Nat
  | []=>[]
  | x::xs=>((x::xs).take k).sum::windows k xs

theorem window_length (k : Nat) (xs : List Nat) : (windows k xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih=>simp [windows,ih]

theorem window_zero (xs : List Nat) : (windows 0 xs).sum=0 := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [windows,ih]

theorem window_succ_sum (k : Nat) (xs : List Nat) :
    (windows (k+1) xs).sum=xs.sum+(windows k xs.tail).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [windows]
    | cons y ys =>
      simp only [windows,List.sum_cons,List.take_succ_cons,List.tail_cons] at *
      omega

theorem window_sum_bound (k : Nat) (xs : List Nat) :
    (windows k xs).sum≤k*xs.sum := by
  induction k generalizing xs with
  | zero => rw [window_zero]; omega
  | succ k ih =>
    rw [window_succ_sum]
    have e:=ih xs.tail
    have tail : xs.tail.sum≤xs.sum := by cases xs <;> simp <;> omega
    have m:=Nat.mul_le_mul_left k tail
    rw [Nat.succ_mul]
    omega

def thresholds (n : Nat) (weights : List Nat) :=
  let W:=(windows 9 weights.reverse).reverse
  (W.zipIdx).map fun (w,i)=>if i<8 then n else 8*(1+w)

theorem thresholds_length (n : Nat) (weights : List Nat) :
    (thresholds n weights).length=weights.length := by simp [thresholds,window_length]

theorem nat_sum_reverse (xs : List Nat) : xs.reverse.sum=xs.sum := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>rw [List.reverse_cons,Scan.Phys.sum_append,ih]; simp; omega

theorem window_reverse_sum (k : Nat) (xs : List Nat) :
    ((windows k xs.reverse).reverse).sum≤k*xs.sum := by
  have e:=window_sum_bound k xs.reverse
  rw [nat_sum_reverse] at e ⊢
  exact e

theorem threshold_bound (n : Nat) (weights : List Nat) (hn : weights.length≤n)
    (hw : weights.sum≤n) : (thresholds n weights).sum≤88*n := by
  let W:=(windows 9 weights.reverse).reverse
  have wl : W.length=weights.length := by simp [W,window_length]
  have wsum := window_reverse_sum 9 weights
  change W.sum≤9*weights.sum at wsum
  unfold thresholds
  change ((W.zipIdx).map fun (w,i)=>if i<8 then n else 8*(1+w)).sum≤_
  have e:=map_sum_mono (W.zipIdx) (fun (w,i)=>if i<8 then n else 8*(1+w))
    (fun (w,i)=>(if i<8 then n else 0)+8*(1+w)) (fun x _=>by rcases x with ⟨w,i⟩; dsimp only; split <;> omega)
  have sum_eq {α : Type} (l : List α) (f g : α→Nat) :
      (l.map (fun x=>f x+g x)).sum=(l.map f).sum+(l.map g).sum := by
    induction l with
    | nil=>simp
    | cons x xs ih=>simp [ih]; omega
  rw [sum_eq] at e
  have first {l : List Nat} (j : Nat) :
      (l.zipIdx j |>.map fun (_,i)=>if i<8 then n else 0).sum≤(8-j)*n := by
    induction l generalizing j with
    | nil => simp
    | cons a as ih =>
      rw [List.zipIdx_cons,List.map_cons,List.sum_cons]
      change (if j<8 then n else 0)+_≤_
      by_cases h : j<8
      · have q:=ih (j+1)
        have he : (8-j)=(8-(j+1))+1 := by omega
        rw [if_pos h,he,Nat.add_mul,Nat.one_mul,Nat.add_comm n]
        exact Nat.add_le_add_right q n
      · have q:=ih (j+1)
        have r : (8-j)=0 := by omega
        have r' : 8-(j+1)=0 := by omega
        rw [r',Nat.zero_mul] at q
        rw [if_neg h,Nat.zero_add,r,Nat.zero_mul]
        exact q
  have second {l : List Nat} (j : Nat) :
      ((l.zipIdx j).map fun (w,_)=>8*(1+w)).sum=8*l.length+8*l.sum := by
    induction l generalizing j with
    | nil=>simp
    | cons a as ih=>
      rw [List.zipIdx_cons,List.map_cons,List.sum_cons,ih,List.length_cons,List.sum_cons]
      dsimp only; omega
  have f := first (l:=W) 0
  have g := second (l:=W) 0
  simp only [Nat.sub_zero] at f
  change _≤8*n at f
  rw [g] at e
  omega

#print axioms window_succ_sum
#print axioms window_sum_bound
#print axioms window_reverse_sum
#print axioms threshold_bound
def budgetLoop (target : Nat) : Nat→Nat→Nat
  | 0,b=>b
  | fuel+1,b=>if target≤b*b then b else budgetLoop target fuel (b+1)

theorem budget_loop_spec (target fuel start : Nat) (existsAtEnd : target≤(start+fuel)*(start+fuel)) :
    let b:=budgetLoop target fuel start
    start≤b ∧ b≤start+fuel ∧ target≤b*b ∧
      ∀ j,start≤j→j<b→j*j<target := by
  induction fuel generalizing start with
  | zero => dsimp [budgetLoop] at *; exact ⟨Nat.le_refl _,Nat.le_refl _,existsAtEnd,by intros; omega⟩
  | succ fuel ih =>
    dsimp only [budgetLoop]
    split
    · rename_i e
      exact ⟨Nat.le_refl _,by omega,e,by intros; omega⟩
    · rename_i e
      have q:=ih (start+1) (by rw [show start+1+fuel=start+(fuel+1) by omega]; exact existsAtEnd)
      dsimp only at q
      refine ⟨by omega,by omega,q.2.2.1,?_⟩
      intro j jl jh
      by_cases hj : j=start
      · subst j; omega
      · exact q.2.2.2 j (by omega) jh

def budget (n K : Nat) := budgetLoop (n*K) n 1

theorem budget_spec (n K : Nat) (kn : K≤n) (kp : 1≤K) :
    1≤budget n K ∧ K≤budget n K ∧ budget n K≤n ∧
      n*K≤budget n K*budget n K ∧ (budget n K-1)*(budget n K-1)<n*K := by
  have q:=budget_loop_spec (n*K) n 1
    (Nat.mul_le_mul (by omega) (by omega : K≤1+n))
  change 1≤budget n K ∧ budget n K≤1+n ∧ n*K≤budget n K*budget n K ∧ (∀ j,1≤j→j<budget n K→j*j<n*K) at q
  have b:=q.1
  have hi : budget n K≤n := by
    by_cases h : budget n K≤n
    · exact h
    · exfalso
      have t:=q.2.2.2 n (by omega) (by omega)
      have le:=Nat.mul_le_mul_left n kn
      omega
  have lower : K≤budget n K := by
    by_cases h : K≤budget n K
    · exact h
    · exfalso
      have e := Nat.mul_lt_mul_of_lt_of_le (show budget n K<K by omega)
        (show budget n K≤n by omega) (show 0<n by omega)
      rw [Nat.mul_comm K n] at e
      omega
  have minimal : (budget n K-1)*(budget n K-1)<n*K := by
    by_cases z : budget n K=1
    · have pos := Nat.mul_pos (show 0<n by omega) (show 0<K by omega)
      simp [z]; exact pos
    · exact q.2.2.2 _ (by omega) (by omega)
  exact ⟨b,lower,hi,q.2.2.1,minimal⟩

theorem budget_four (n K L : Nat) (kp : 1≤K) (kn : K≤n) (ln : L≤n) (kl : 4*K≤L) :
    2*(budget n K-1)≤budget n L-1 := by
  have q:=budget_spec n K kn kp
  have r:=budget_spec n L ln (by omega)
  have le := Nat.mul_le_mul_left n kl
  have lt := Nat.mul_lt_mul_of_pos_left q.2.2.2.2 (by decide : 0<4)
  have tot : (2*(budget n K-1))*(2*(budget n K-1))<budget n L*budget n L := by
    rw [show (2*(budget n K-1))*(2*(budget n K-1))=4*((budget n K-1)*(budget n K-1)) by
      simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]; omega]
    exact Nat.lt_of_lt_of_le lt (Nat.le_trans (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using le) r.2.2.2.1)
  by_cases h : 2*(budget n K-1)≤budget n L-1
  · exact h
  · have e := Nat.mul_le_mul (show budget n L≤2*(budget n K-1) by omega)
      (show budget n L≤2*(budget n K-1) by omega)
    omega

def nextScale (K : Nat) := if K=1 then 3 else 2*K

def scaleLoop (n : Nat) : Nat→Nat→List Nat
  | 0,_=>[]
  | fuel+1,K=> if K≤n then K::scaleLoop n fuel (nextScale K) else []

def scaleList (n : Nat) := scaleLoop n (n+1) 1

theorem next_scale_double (K : Nat) : 2*K≤nextScale K := by unfold nextScale; split <;> omega

theorem scale_loop_props (n fuel K : Nat) (kp : 1≤K) :
    (∀ x∈scaleLoop n fuel K,K≤x ∧ x≤n) ∧
      (scaleLoop n fuel K).Pairwise (fun x y=>2*x≤y) := by
  induction fuel generalizing K with
  | zero => simp [scaleLoop]
  | succ fuel ih =>
    rw [scaleLoop]
    split
    · rename_i kn
      have e:=next_scale_double K
      obtain ⟨head,tail⟩:=ih (nextScale K) (by omega)
      refine ⟨?_,List.pairwise_cons.mpr ⟨?_,tail⟩⟩
      · intro x m
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨Nat.le_refl _,kn⟩
        · have q:=head x m; omega
      · intro x m
        have q:=head x m; omega
    · simp

theorem scale_props (n : Nat) :
    (∀ x∈scaleList n,1≤x ∧ x≤n) ∧
      (scaleList n).Pairwise (fun x y=>2*x≤y) := scale_loop_props n (n+1) 1 (by decide)

theorem reverse_geo_sum (xs : List Nat) (top : Nat)
    (bound : ∀ x∈xs,x≤top) (geo : xs.Pairwise (fun a b=>2*b≤a)) :
    xs.sum≤2*top := by
  induction xs generalizing top with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨p,g⟩:=List.pairwise_cons.mp geo
    have ha:=bound a (by simp)
    have e:=ih (a/2) (fun x m=>by have q:=p x m; omega) g
    simp only [List.sum_cons]
    omega

theorem geo_sum (xs : List Nat) (top : Nat)
    (bound : ∀ x∈xs,x≤top) (geo : xs.Pairwise (fun a b=>2*a≤b)) :
    xs.sum≤2*top := by
  have e:=reverse_geo_sum xs.reverse top (fun x m=>bound x (List.mem_reverse.mp m))
    (List.pairwise_reverse.mpr geo)
  rwa [nat_sum_reverse] at e

theorem scale_sum (n : Nat) : (scaleList n).sum≤2*n :=
  geo_sum _ n (fun x m=>((scale_props n).1 x m).2) (scale_props n).2

theorem scale_length (n : Nat) : (scaleList n).length≤2*n := by
  have e:=map_sum_mono (scaleList n) (fun _=>1) id (fun x m=>((scale_props n).1 x m).1)
  have sumones (xs : List Nat) : (xs.map (fun _=>1)).sum=xs.length := by
    induction xs with
    | nil=>rfl
    | cons a xs ih=>simp [ih]; omega
  rw [sumones,List.map_id] at e
  exact Nat.le_trans e (scale_sum n)

#print axioms budget_loop_spec
#print axioms budget_spec
#print axioms budget_four
#print axioms scale_loop_props
#print axioms geo_sum
#print axioms scale_sum
#print axioms scale_length

def alternate : List Nat → List Nat
  | []=>[]
  | [a]=>[a]
  | a::_::xs=>a::alternate xs

theorem alternate_mem (xs : List Nat) : ∀ a∈alternate xs,a∈xs := by
  fun_induction alternate with
  | case1 => simp [alternate]
  | case2 a => simp [alternate]
  | case3 a b xs ih =>
    intro x m
    simp only [alternate,List.mem_cons] at m ⊢
    rcases m with e|m
    · exact Or.inl e
    · exact Or.inr (Or.inr (ih x m))

theorem alternate_four (xs : List Nat) (h : xs.Pairwise (fun a b=>2*a≤b)) :
    (alternate xs).Pairwise (fun a b=>4*a≤b) := by
  fun_induction alternate with
  | case1 => simp [alternate]
  | case2 a => simp [alternate]
  | case3 a b xs ih =>
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp h
    obtain ⟨head2,tail2⟩:=List.pairwise_cons.mp tail
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih tail2⟩
    intro c m
    have e:=head b (by simp)
    have f:=head2 c (alternate_mem xs c m)
    omega

theorem alternate_sum (xs : List Nat) (f : Nat→Nat) :
    (xs.map f).sum=((alternate xs).map f).sum+((alternate xs.tail).map f).sum := by
  fun_induction alternate with
  | case1 => simp [alternate]
  | case2 a => simp [alternate]
  | case3 a b xs ih =>
    simp only [alternate,List.map_cons,List.sum_cons,List.tail_cons]
    have eq : alternate (b::xs)=b::alternate xs.tail := by
      cases xs <;> rfl
    rw [eq,List.map_cons,List.sum_cons]
    omega

theorem budget_minus_geo (n : Nat) (xs : List Nat) 
    (h : ∀ x∈xs,1≤x ∧ x≤n) (p : xs.Pairwise (fun a b=>4*a≤b)) :
    (xs.map (fun K=>budget n K-1)).sum≤2*n := by
  apply geo_sum _ n
  · intro x m
    obtain ⟨K,k,e⟩:=List.mem_map.mp m
    have q:=budget_spec n K (h K k).2 (h K k).1
    omega
  · induction xs with
    | nil=>simp
    | cons K xs ih =>
      obtain ⟨head,tail⟩:=List.pairwise_cons.mp p
      rw [List.map_cons,List.pairwise_cons]
      refine ⟨?_,ih (fun x m=>h x (by simp [m])) tail⟩
      intro B m
      obtain ⟨L,l,e⟩:=List.mem_map.mp m
      rw [←e]
      exact budget_four n K L (h K (by simp)).1 (h K (by simp)).2 
        (h L (by simp [l])).2 (head L l)

theorem budget_sum (n : Nat) : ((scaleList n).map (budget n)).sum≤6*n := by
  let xs:=scaleList n
  have p:=(scale_props n).2
  have h:=(scale_props n).1
  have first:=budget_minus_geo n (alternate xs) (fun x m=>h x (alternate_mem xs x m)) (alternate_four xs p)
  have tail : ∀ x∈xs.tail,1≤x ∧ x≤n := fun x m=>h x (List.mem_of_mem_tail m)
  have p2 : xs.tail.Pairwise (fun a b=>2*a≤b) := List.Pairwise.tail p
  have second:=budget_minus_geo n (alternate xs.tail) (fun x m=>tail x (alternate_mem xs.tail x m)) (alternate_four xs.tail p2)
  have sum:=alternate_sum xs (fun K=>budget n K-1)
  have splitSum (ys : List Nat) (hp : ∀ k∈ys,1≤budget n k) :
      (ys.map (budget n)).sum=(ys.map (fun K=>budget n K-1)).sum+ys.length := by
    induction ys with
    | nil=>rfl
    | cons k ys ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have e:=hp k (by simp)
      rw [ih (fun z m=>hp z (by simp [m]))]
      omega
  have e:=splitSum xs (fun k m=>(budget_spec n k (h k m).2 (h k m).1).1)
  have l:=scale_length n
  change xs.length≤2*n at l
  change (xs.map (budget n)).sum≤6*n
  omega

#print axioms alternate_mem
#print axioms alternate_four
#print axioms alternate_sum
#print axioms budget_minus_geo
#print axioms budget_sum

theorem map_sum_add {α : Type} (xs : List α) (f g : α→Nat) :
    (xs.map (fun x=>f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp only [List.map_cons,List.sum_cons,ih]; omega

theorem map_sum_mul {α : Type} (xs : List α) (c : Nat) (f : α→Nat) :
    (xs.map (fun x=>c*f x)).sum=c*(xs.map f).sum := by
  induction xs with
  | nil=>simp
  | cons a xs ih=>simp [ih,Nat.mul_add]

def naturalCount (K : Nat) (xs : List SchedUnit) :=
  xs.countP (fun u=>decide (K≤u.T+3*u.w))

def naturalBill (Ks : List Nat) (xs : List SchedUnit) :=
  (Ks.map fun K=>K*naturalCount K xs).sum

theorem natural_bill_transpose (Ks : List Nat) (xs : List SchedUnit) :
    naturalBill Ks xs=(xs.map fun u=>(Ks.filter (fun K=>decide (K≤u.T+3*u.w))).sum).sum := by
  have row (Ks : List Nat) (cap : Nat) :
      (Ks.map (fun k=>k*(if k≤cap then 1 else 0))).sum=(Ks.filter (fun k=>decide (k≤cap))).sum := by
    induction Ks with
    | nil=>rfl
    | cons k Ks ih =>
      by_cases e : k≤cap <;> simp [e,ih]
  induction xs with
  | nil=>
    simp [naturalBill,naturalCount]
    induction Ks with
    | nil=>rfl
    | cons k Ks ih=>simp [ih]
  | cons u xs ih =>
    have e : ∀ K, naturalCount K (u::xs)=naturalCount K xs+(if K≤u.T+3*u.w then 1 else 0) := by
      intro K; simp [naturalCount,List.countP_cons]
    unfold naturalBill at *
    simp only [List.map_cons,List.sum_cons]
    rw [←ih]
    have eq : Ks.map (fun K=>K*naturalCount K (u::xs))=
        Ks.map (fun K=>K*naturalCount K xs+K*(if K≤u.T+3*u.w then 1 else 0)) := by 
      apply List.map_congr_left
      intro K _
      rw [e,Nat.mul_add]
    rw [eq,map_sum_add,row]
    omega

theorem natural_bill_bound (n : Nat) (xs : List SchedUnit)
    (mass : (xs.map SchedUnit.w).sum≤n)
    (th : (xs.map SchedUnit.T).sum≤88*n) :
    naturalBill (scaleList n) xs≤182*n := by
  rw [natural_bill_transpose]
  have q:=map_sum_mono xs (fun u=>
      ((scaleList n).filter (fun K=>decide (K≤u.T+3*u.w))).sum)
      (fun u=>2*(u.T+3*u.w)) (fun u _=>by
       apply geo_sum
       · intro K m
         have v:=(List.mem_filter.mp m).2
         simpa using v
       · exact List.Pairwise.filter _ (scale_props n).2)
  rw [map_sum_mul,map_sum_add,map_sum_mul] at q
  omega

theorem weighted_artificial (n K B arts : Nat)
    (bp : 0<B) (sq : n*K≤B*B) (work : B*arts≤2*n) :
    K*arts≤2*B := by
  have e:=Nat.mul_le_mul_left K work
  have f:=Nat.mul_le_mul_left 2 sq
  have g : B*(K*arts)≤B*(2*B) := by
    exact Nat.le_trans (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using e)
      (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using f)
  exact Nat.le_of_mul_le_mul_left g bp

def scheduledAt (n K : Nat) (xs : List SchedUnit) :=
  2*K*(scheduleRun K (budget n K) xs).blocks.length

theorem schedule_scale_bill (n K : Nat) (xs : List SchedUnit)
    (m : (xs.map SchedUnit.w).sum≤n) (kp : 1≤K) (kn : K≤n) :
    scheduledAt n K xs≤4*(K*naturalCount K xs)+4*budget n K+2*K := by
  let B:=budget n K
  let s:=scheduleRun K B xs
  have h:=schedule_run_bounds K B xs
  have b:=budget_spec n K kn kp
  have art:=weighted_artificial n K B s.artificial (by omega) b.2.2.2.1 (by change B*(scheduleRun K B xs).artificial≤2*n; omega)
  have bl:=Nat.mul_le_mul_left (2*K) h.1
  change 2*K*s.blocks.length≤2*K*(2*naturalCount K xs+s.artificial+1) at bl
  unfold scheduledAt
  change 2*K*s.blocks.length≤4*(K*naturalCount K xs)+4*B+2*K
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at bl
  rw [show K*(2*naturalCount K xs)=2*(K*naturalCount K xs) by ac_rfl] at bl
  rw [Nat.mul_assoc]
  omega

theorem scheduled_total (n : Nat) (xs : List SchedUnit)
    (m : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n) :
    ((scaleList n).map (fun K=>scheduledAt n K xs)).sum≤756*n := by
  have h:=map_sum_mono (scaleList n) (fun K=>scheduledAt n K xs)
    (fun K=>4*(K*naturalCount K xs)+4*budget n K+2*K)
    (fun K k=>schedule_scale_bill n K xs m ((scale_props n).1 K k).1 ((scale_props n).1 K k).2)
  rw [map_sum_add,map_sum_add,map_sum_mul,map_sum_mul,map_sum_mul,List.map_id'] at h
  have a:=natural_bill_bound n xs m th
  have b:=budget_sum n
  have c:=scale_sum n
  unfold naturalBill at a
  omega

#print axioms map_sum_add
#print axioms map_sum_mul
#print axioms natural_bill_transpose
#print axioms natural_bill_bound
#print axioms weighted_artificial
#print axioms schedule_scale_bill
#print axioms scheduled_total

end P2775Temporal.AFBridge