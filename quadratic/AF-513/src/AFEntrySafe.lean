import AFBox
import OfferFees
namespace P2775Temporal.AFBridge
open Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s : Nat} {A : Holes}

-- The old certificate requires a+l<n. AF permits temporarily a+l<=n+2.
-- Same geometric proof, with a slightly looser bound on paid objects.
theorem offer_price_af {t : EntryState} {p : Nat}
    (off : ArithmeticOffer T s A t p) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) : p≤40*(T.vertices.length*T.vertices.length) := by
  obtain ⟨b,_,bc,width⟩ := offer_debt_width off vs ns va ha
  have pos : 1≤T.vertices.length := List.length_pos_of_mem vs
  have rear : (rearPoints T s A).length≤T.vertices.length := List.filter_sublist.length_le
  obtain ⟨d,y,h,H,v,P,c,r,e,pk,low,cap,neg,⟨q,W,i,m,na,nl,nc,price⟩,bill⟩ :=
    off.real vs ns va ha
  obtain ⟨ax,vh,span⟩ := e.axis vs ns va ha
  have ht := Nat.le_trans ax.bound (depth_size ax.vy)
  have := initial_size e ht
  have small := m.cap ax pk low span
  have size := m.size ax pk
  have corelen : (core T y h q).length=h := by simp [core,home,mainRange]
  have aux {R : List Wire} {a l : List Supply} {j : List Nat}
      (eq : rearPrice T s R a l j=r)
      (room : R.length+a.length+l.length+j.length≤8*T.vertices.length) :
      r≤8*(T.vertices.length*T.vertices.length) := by
    rw [← eq,← Nat.mul_assoc]
    exact Nat.le_trans (rear_price_size _ _) (Nat.mul_le_mul_right _ room)
  have bound := aux price (by rw [List.length_append,corelen,na,nl,nc]; omega)
  have := Nat.mul_le_mul_left T.vertices.length pos
  rw [Nat.mul_one] at this
  omega

theorem source_cost_bound (G : Scan.Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) {a l b : Nat} {c : Int}
    (src : ESource G s A a l b c) : 0≤c ∧ c≤40*(T.vertices.length*T.vertices.length:Nat) := by
  obtain ⟨t,p,off,e,pc⟩ := (raw_label_iff G vs ns va ha).mp ((ESource_exact G vs ns va ha).mp src)
  have z := (code_offer_iff vs ns va ha).mp (init_offer_sound G vs ns off)
  have h := offer_price_af z vs ns va ha
  change c=p at pc
  omega

theorem source_inf (G : Scan.Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (hi : T.vertices.length≤1000)
    {a l b : Nat} {c : Int} (src : ESource G s A a l b c) : 0≤c ∧ c≤40000000 := by
  have h := source_cost_bound G vs ns va ha src
  have q := Nat.mul_le_mul hi hi
  omega

theorem short_inf (G : Scan.Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (hi : T.vertices.length≤1000)
    {a L b : Nat} {c : Int} (src : ShortSource G s A L a b c) : 0≤c ∧ c≤40000000 :=
  source_inf G vs ns va ha hi (a:=a) (l:=0) (b:=b) (Or.inr (Or.inl ⟨L,c,by omega,src,by simp⟩))

def einf : Int := 1000000000

def encodeE (p : Option Int) : Int := p.getD einf
def decodeE (p : Int) : Option Int := if p<einf then some p else none

theorem decode_encode (p : Option Int) (h : ∀ x, p=some x→x<einf) :
    decodeE (encodeE p)=p := by
  cases p with
  | none => simp [decodeE,encodeE]
  | some x => simp [decodeE,encodeE,h x rfl]

theorem sentinel_min (p q : Int) : decodeE (min p q)=minOpt (decodeE p) (decodeE q) := by
  unfold decodeE minOpt
  by_cases hp : p<einf <;> by_cases hq : q<einf <;> simp [hp,hq,Int.min_def] <;>
    repeat' first | omega | split

theorem sentinel_plus (p d : Int) (pos : 0≤d)
    (finite : p<einf→p+d<einf) :
    decodeE (p+d)=(decodeE p).map (·+d) := by
  unfold decodeE
  by_cases h : p<einf
  · simp [h,finite h]
  · have q : ¬p+d<einf := by omega
    simp [q,h]

theorem triangle_margin (n l : Nat) (nlim : n≤1003) (ll : l<n) :
    l*(l+1)/2≤503506 ∧ (einf:Int)+(l*(l+1)/2:Nat)≤2147483647 := by
  have b := Nat.mul_le_mul (show l≤1002 by omega) (show l+1≤1003 by omega)
  unfold einf
  omega

theorem entry_n_bound (hi : T.vertices.length≤1000) : entryN T s A≤1003 := by
  have h : (rearPoints T s A).length≤T.vertices.length := List.filter_sublist.length_le
  unfold entryN; omega

#print axioms offer_price_af
#print axioms source_cost_bound
#print axioms source_inf
#print axioms short_inf
#print axioms decode_encode
#print axioms sentinel_min
#print axioms sentinel_plus
#print axioms triangle_margin
#print axioms entry_n_bound
theorem base_write_inf (G : Scan.Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (hi : T.vertices.length≤1000)
    {w : EWrite} (mem : w∈baseWrites G s A) : 0≤w.c ∧ w.c≤40000000 := by
  unfold baseWrites at mem
  simp only [List.mem_append] at mem
  rcases mem with (m|m)|m
  · have q := (directWrite_exact T s A w).mp m
    exact source_inf G vs ns va ha hi (a:=w.k.a) (l:=w.k.l) (b:=w.k.b) (Or.inl q)
  · have q := short_payload_bound vs ns va ha m
    have bb : w.k.b=(w.k.b-3)+3 := by omega
    have e : w=EWrite.mk ⟨w.k.l,w.k.a,w.k.b-3+3⟩ w.c := by cases w; next k c=>cases k; simp_all
    rw [e] at m
    exact short_inf G vs ns va ha hi ((shortWrite_exact G vs ns _ _ _ _).mp m)
  · have e : w=EWrite.mk ⟨w.k.l,w.k.a,w.k.b⟩ w.c := by cases w; next k c=>cases k; rfl
    rw [e] at m
    exact source_inf G vs ns va ha hi (Or.inr (Or.inr ((longWrite_exact G vs ns _ _ _ _).mp m)))

theorem finite_grid_safe (G : Scan.Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (hi : T.vertices.length≤1000)
    (k : EntryKey) (valid : keyValid (entryN T s A) k) {c : Int}
    (h : getE (baseGrid G s A) k=some c) : 0≤c ∧ c≤40000000 := by
  have f B := grid_exact (entryN T s A) (baseWrites G s A) k valid B
  change getE (applyWrites (newGrid (entryN T s A)) (baseWrites G s A)) k=some c at h
  obtain ⟨w,m,e,le⟩ := (f c).mp ⟨c,h,Int.le_refl _⟩
  have b := base_write_inf G vs ns va ha hi m
  obtain ⟨p,ep,pl⟩ := (f w.c).mpr ⟨w,m,e,Int.le_refl _⟩
  rw [h] at ep
  simp at ep
  omega

theorem safe_finish_price {n l : Nat} {p : Int}
    (nlim : n≤1003) (ll : l<n) (pc : 0≤p ∧ p≤40000000) :
    0≤p+(l*(l+1)/2:Nat) ∧ p+(l*(l+1)/2:Nat)<einf ∧
      einf+(l*(l+1)/2:Nat)≤2147483647 := by
  obtain ⟨x,y⟩ := triangle_margin n l nlim ll
  unfold einf at *
  omega

theorem sum_length_bound (xs : List Nat) (M : Nat) (h : ∀ x∈xs, x≤M) :
    xs.sum≤xs.length*M := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    have a' := h a (by simp)
    have q := ih (fun x m=>h x (by simp [m]))
    omega

theorem finish_write_bound (g : EGrid) (n : Nat) : (finishWrites g n).length≤3*n*n := by
  unfold finishWrites
  rw [List.length_flatMap]
  have h : ∀ a∈List.range n, ((List.range 3).flatMap (colWrites g n a)).length≤3*n := by
    intro a m
    rw [List.length_flatMap]
    have h2 := sum_length_bound ((List.range 3).map (fun b=>(colWrites g n a b).length)) n
      (fun x mx=>by obtain ⟨b,_,rfl⟩:=List.mem_map.mp mx; exact Nat.le_trans (col_length g n a b) (Nat.sub_le _ _))
    simpa using h2
  have z := sum_length_bound ((List.range n).map fun a => ((List.range 3).flatMap (colWrites g n a)).length) (3*n)
    (fun x mx=>by obtain ⟨a,m,rfl⟩:=List.mem_map.mp mx; exact h a m)
  simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using z

#print axioms base_write_inf
#print axioms finite_grid_safe
#print axioms safe_finish_price
#print axioms finish_write_bound
theorem fast_box_sub (w : CurveBox) (ok : w.ok) {z : EWrite} (m : z∈fastBox w) :
    z∈rawBox w := by
  obtain ⟨v,i,vp,vh,ic,e⟩ := (fast_box_mem w z).mp m
  let x:=scanRows (entryRows w.peer w.arm w.fixed w.d w.H w.start v)
    (entryUpper w.H w.fixed.length w.hi) (max w.lo v) i
  have h := curve_box_min w ok v i vp vh ic
  change w.lo≤x ∧ x≤w.hi ∧ v≤x ∧ i≤w.H+w.fixed.length-x ∧ _ at h
  exact (raw_box_mem w z).mpr ⟨x,v,i,h.1,h.2.1,vp,h.2.2.1,h.2.2.2.1,e⟩

theorem carry_selected_sub (G : Scan.Adj T) (vs : T.valid s) (ns : s≠T.root) {w : EWrite}
    (m : w∈carrySelected G s A) : w∈specLongWrites G s A := by
  obtain ⟨x,mx,mw⟩ := List.mem_flatMap.mp m
  have ⟨par,ok⟩ := all_specs_good G vs ns mx
  have m' := fast_box_sub _ ok ((carry_box_mem _ _).mp mw)
  have m'' := (raw_box_exact G s A x.u x.y x.d x.blocked x.lo x.hi x.walk x.need par ok w).mp m'
  obtain ⟨f,mf,mw'⟩ := List.mem_flatMap.mp m''
  exact List.mem_flatMap.mpr ⟨f,(all_specs_inputs G s A f).mp (List.mem_flatMap.mpr ⟨x,mx,mf⟩),mw'⟩

theorem carry_write_safe (G : Scan.Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (hi : T.vertices.length≤1000)
    {w : EWrite} (m : w∈carrySelected G s A) : keyValid (entryN T s A) w.k ∧ 0≤w.c ∧ w.c≤40000000 := by
  have good := carry_selected_sub G vs ns m
  have base : w∈baseWrites G s A := List.mem_append_right _ good
  exact ⟨base_valid vs ns va ha base,base_write_inf G vs ns va ha hi base⟩

theorem pointer_run_length (f : Nat→Nat→Int) (upper : Nat→Nat) (lo k i prev : Nat) :
    (pointerRun f upper lo k i prev).length=k := by
  induction k generalizing i prev with
  | zero => rfl
  | succ k ih => simp [pointerRun,ih]

theorem carry_row_length (w : CurveBox) (v : Nat) :
    (carryBoxRow w v).length=w.H+w.fixed.length-max w.lo v+1 := by
  simp [carryBoxRow,List.length_zipIdx,pointer_run_length]

def rowWork (w : CurveBox) (v : Nat) :=
  let lo:=max w.lo v
  let upper:=entryUpper w.H w.fixed.length w.hi
  let f:=entryRows w.peer w.arm w.fixed w.d w.H w.start v
  scanCost f upper lo (w.H+w.fixed.length-lo)

def boxWork (w : CurveBox) := ((intRange 1 w.hi).map (rowWork w)).sum

theorem row_work_bound (w : CurveBox) (ok : w.ok) {v : Nat} (vp : 1≤v) (vh : v≤w.hi) :
    rowWork w v≤w.H+w.fixed.length+1+w.hi := by
  let i:=w.H+w.fixed.length-max w.lo v
  have e := curve_box_min w ok v i vp vh (Nat.le_refl _)
  dsimp only at e
  dsimp only [rowWork]
  have h := e.2.2.2.2.2
  change _+_ = i+1+w.hi at h
  dsimp [i] at h
  omega

theorem box_work_bound (w : CurveBox) (ok : w.ok) :
    boxWork w≤w.hi*(w.H+w.fixed.length+1+w.hi) := by
  unfold boxWork
  have b := sum_length_bound ((intRange 1 w.hi).map (rowWork w)) (w.H+w.fixed.length+1+w.hi)
    (fun x m=>by
      obtain ⟨v,mv,rfl⟩:=List.mem_map.mp m
      obtain ⟨vp,vh⟩:=mem_intRange.mp mv
      exact row_work_bound w ok vp vh)
  have len : (intRange 1 w.hi).length=w.hi := by unfold intRange; split <;> simp <;> omega
  simpa [len] using b

theorem carry_box_count (w : CurveBox) :
    (carryBox w).length≤w.hi*(w.H+w.fixed.length+1) := by
  unfold carryBox
  rw [List.length_flatMap]
  have b := sum_length_bound ((intRange 1 w.hi).map fun v=>(carryBoxRow w v).length) (w.H+w.fixed.length+1)
    (fun x m=>by obtain ⟨v,_,rfl⟩ := List.mem_map.mp m; rw [carry_row_length]; omega)
  have len : (intRange 1 w.hi).length=w.hi := by unfold intRange; split <;> simp <;> omega
  simpa [len] using b

#print axioms carry_selected_sub
#print axioms carry_write_safe
#print axioms pointer_run_length
#print axioms row_work_bound
#print axioms box_work_bound
#print axioms carry_box_count
end P2775Temporal.AFBridge