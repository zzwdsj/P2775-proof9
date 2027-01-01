import Price
namespace Bridge
open Audit Round2

structure Parking where
  k : Int
  need : Nat → Nat
  last : Int → Int
  seq : Int → List Int

-- AF.cpp 183-191. end is the last station strictly before the cut.
def allowed (p : Parking) (r : Req) (a : Int) (t : Nat) : Bool :=
  decide (t ≤ (p.seq a).length) &&
    (decide (t ≤ 1) || decide (((p.seq a)[t-2]?).getD 0 < p.last (r.d-1)))
def avail (p : Parking) (r : Req) (a : Int) (t : Nat) :=
  if t = 0 then a-r.d else
    p.k-1-r.d + min (p.last (r.d-1)) (((p.seq a)[t-1]?).getD 0)

def options (p : Parking) (r : Req) (a : Int) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, t =>
    if allowed p r a t then
      let rest := options p r a fuel (t+1)
      if 0 ≤ avail p r a t then t::rest else rest
    else []

def stops (p : Parking) (r : Req) (x : State) := options p r x.a 4 (p.need r.i)
def Permitted (p : Parking) (r : Req) (a : Int) (t : Nat) : Prop :=
  p.need r.i ≤ t ∧ t < p.need r.i+4 ∧ 0 ≤ avail p r a t ∧
  ∀ u, p.need r.i ≤ u → u ≤ t → allowed p r a u = true

theorem options_spec (p : Parking) (r : Req) (a : Int) (fuel b : Nat) :
    (options p r a fuel b).length ≤ fuel ∧
    ∀ t, t ∈ options p r a fuel b ↔ b ≤ t ∧ t < b+fuel ∧ 0 ≤ avail p r a t ∧
      ∀ u, b ≤ u → u ≤ t → allowed p r a u = true := by
  induction fuel generalizing b with
  | zero =>
    refine ⟨by simp [options],?_⟩
    intro t
    constructor
    · simp [options]
    · rintro ⟨_,_,_⟩; omega
  | succ k ih =>
    obtain ⟨len,h⟩ := ih (b+1)
    rw [options]
    split
    next go =>
      constructor
      · split <;> simp only [List.length_cons] <;> omega
      · intro t
        have eq : (∀ u, b ≤ u → u ≤ t → allowed p r a u = true) ↔
            (∀ u, b+1 ≤ u → u ≤ t → allowed p r a u = true) := by
          constructor
          · exact fun f u hb ht => f u (by omega) ht
          · intro f u hb ht
            by_cases e : u=b
            · subst u; exact go
            · exact f u (by omega) ht
        rw [eq]
        by_cases e : t=b
        · subst t
          have none : b ∉ options p r a k (b+1) := fun m => by have := ((h b).mp m).1; omega
          have empty : ∀ u, b+1 ≤ u → u ≤ b → allowed p r a u = true := by intros; omega
          split
          next yes => exact ⟨fun _ => ⟨by omega,by omega,yes,empty⟩,fun _ => by simp⟩
          next no => exact ⟨fun m => False.elim (none m),fun x => False.elim (no x.2.2.1)⟩
        · have le : b ≤ t ↔ b+1 ≤ t := by omega
          split <;> simp only [List.mem_cons,h,e,false_or,le,show b+(k+1)=b+1+k by omega]
    next no =>
      refine ⟨by simp,?_⟩
      intro t
      constructor
      · simp
      · rintro ⟨le,_,_,all⟩
        exact False.elim (no (all b (Nat.le_refl _) le))

theorem option_reads {p : Parking} {r : Req} {a : Int} {t : Nat}
    (h : allowed p r a t = true) :
    (1 < t → t-2 < (p.seq a).length) ∧ (0 < t → t-1 < (p.seq a).length) := by
  have := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  omega

inductive Check where | outside | capacity | enter
  deriving DecidableEq, Repr

def check (p : Parking) (r : Req) (x : State) : Check :=
  let j := back r x
  if amount r x j < 0 ∨ (r.g : Int) < amount r x j then .outside
  else if r.holes < r.u-j ∨ r.tasks < p.k then .capacity else .enter

def Fits (p : Parking) (r : Req) (x : State) : Prop :=
  valid r x (back r x) ∧ r.u-back r x ≤ r.holes ∧ p.k ≤ r.tasks

theorem check_iff (p : Parking) (r : Req) (x : State) :
    (check p r x = .outside ↔ ¬valid r x (back r x)) ∧
    (check p r x = .enter ↔ Fits p r x) := by
  unfold check Fits valid
  dsimp only
  split
  · simp <;> omega
  · split <;> simp <;> omega

structure Batch where
  l : Nat
  n : Nat
  m : Nat
  ask : Nat → Req
  f : Nat → State
  park : Parking

def raw (b : Batch) : Matrix := fun i j => value (b.ask i) (b.f j)
def matrix (b : Batch) : Matrix := view (raw b) b.n b.m
def priority (b : Batch) : Priority := fun j => (b.f j).a
def selected (b : Batch) := dispatch (matrix b) (priority b) b.n b.m

structure Write where
  src : Call
  dst : Nat
  t : Nat
  state : State
  deriving Repr, DecidableEq

def push (b : Batch) (c : Call) (t : Nat) : Write :=
  let r := b.ask c.1
  let x := b.f c.2
  let a := avail b.park r x.a t
  ⟨c,b.l+r.i,t,⟨a,b.park.k-a,r.u-back r x,realCost r x + 4*t⟩⟩

structure Frame where
  src : Call
  shift : Nat
  status : Check
  writes : List Write

def callback (b : Batch) (c : Call) : Frame :=
  let r := b.ask c.1
  let x := b.f c.2
  let z := check b.park r x
  ⟨c,back r x,z,if z = .enter then (stops b.park r x).map (push b c) else []⟩

def frames (b : Batch) := (selected b).calls.map (callback b)
def writes (b : Batch) := (frames b).flatMap Frame.writes
def forRow (b : Batch) (q : Nat) := (writes b).filter (fun w => w.src.1 == q)

theorem frame_order (b : Batch) :
    (frames b).map Frame.src = (selected b).calls ∧
    writes b = (selected b).calls.flatMap (fun c => (callback b c).writes) := by
  simp [frames,writes,List.map_map,Function.comp_def,callback,List.flatMap_map]

theorem callback_spec (b : Batch) (c : Call) :
    let r := b.ask c.1
    let x := b.f c.2
    (callback b c).writes.length ≤ 4 ∧
    ∀ w, w ∈ (callback b c).writes ↔ Fits b.park r x ∧
      ∃ t, Permitted b.park r x.a t ∧ push b c t = w := by
  dsimp only [callback,stops]
  obtain ⟨len,h⟩ := options_spec b.park (b.ask c.1) (b.f c.2).a 4 (b.park.need (b.ask c.1).i)
  split
  next ok =>
    have fit := (check_iff _ _ _).2.mp ok
    simp only [List.length_map,List.mem_map,h,fit,true_and,Permitted]
    exact ⟨len,fun _ => trivial⟩
  next no =>
    have bad := mt (check_iff _ _ _).2.mpr no
    simp [bad]

theorem row_order (b : Batch) (q : Nat) :
    forRow b q = (atQ q (selected b).calls).flatMap (fun c => (callback b c).writes) := by
  unfold forRow
  rw [(frame_order b).2]
  induction (selected b).calls with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,List.filter_append,ih]
    have h : ∀ w ∈ (callback b c).writes, w.src = c := by
      intro w m
      obtain ⟨_,t,_,rfl⟩ := (callback_spec b c).2 w |>.mp m
      rfl
    unfold atQ
    rw [List.filter_cons]
    split
    next yes =>
      rw [List.flatMap_cons]
      have eq : ((callback b c).writes.filter (fun w => w.src.1 == q)) = (callback b c).writes :=
        List.filter_eq_self.mpr (fun w m => by rw [h w m];exact yes)
      rw [eq]
    next no =>
      have eq : ((callback b c).writes.filter (fun w => w.src.1 == q)) = [] :=
        List.filter_eq_nil_iff.mpr (fun w m => by rw [h w m];simpa using no)
      rw [eq,List.nil_append]

#print axioms options_spec
#print axioms option_reads
#print axioms check_iff
#print axioms frame_order
#print axioms callback_spec
#print axioms row_order
end Bridge
