import Batch
namespace Bridge
open Round2

variable {b : Batch} {w : Write} {i j d : Nat}

theorem write_iff :
    w ∈ writes b ↔ ∃ i j, (i,j) ∈ (selected b).calls ∧
      Fits b.park (b.ask i) (b.f j) ∧
      ∃ t, Permitted b.park (b.ask i) (b.f j).a t ∧ push b (i,j) t = w := by
  rw [(frame_order b).2,List.mem_flatMap]
  constructor
  · rintro ⟨⟨i,j⟩,mem,h⟩
    exact ⟨i,j,mem,((callback_spec b (i,j)).2 w).mp h⟩
  · rintro ⟨i,j,mem,h⟩
    exact ⟨(i,j),mem,((callback_spec b (i,j)).2 w).mpr h⟩

theorem positive {r : Req} {x : State} (a : Data r x) : 0 < r.u-back r x := by
  have h := shift_bound r x
  by_cases b : r.virt = true
  · have := a.ueq b; omega
  · have := a.pos
    simp [v,b] at h
    omega

theorem write_sound (a : Input b) (m : w ∈ writes b) :
    let r := b.ask w.src.1
    let x := b.f w.src.2
    w.src.1 < b.n ∧ w.src.2 < b.m ∧ w.dst = b.l+r.i ∧
    0 < w.state.b ∧ w.state.b ≤ r.holes ∧ w.state.a+w.state.l = b.park.k ∧
    b.park.k ≤ r.tasks ∧ 0 ≤ w.state.a ∧
    0 ≤ x.b-r.H-w.state.b ∧ x.b-r.H-w.state.b ≤ r.g ∧
    w.state.c = x.c + r.d*(b.park.k+w.state.b) + r.F + r.G (x.b-r.H-w.state.b) + 4*w.t ∧
    w.state.c + r.d*back r x - (r.W (v r)-r.W (v r-back r x : Nat)) =
      value r x + r.d*(b.park.k+r.u) + r.F + 4*w.t := by
  obtain ⟨i,j,mem,fit,t,ok,rfl⟩ := write_iff.mp m
  obtain ⟨hi,hj,_⟩ := callback_filter a mem
  have h := a.cells _ _ hi hj
  have f := fee_identity h fit.1 (4*t)
  rw [a.fixed _ hj] at f
  refine ⟨hi,hj,rfl,positive h,fit.2.1,?_,fit.2.2,ok.2.2.1,fit.1.1,fit.1.2,?_,f⟩
  · dsimp only [push]; omega
  · dsimp only [push,realCost,amount]
    rw [a.fixed _ hj]

-- Each budget has a real push if the requested debt fits and parking exists.
-- The stronger callback-level result four_cover has neither precondition.
theorem writes_cover (a : Input b) (hi : i < b.n) (hd : d < 4) (ex : Feasible b i)
    (cap : (b.ask i).u ≤ (b.ask i).holes) (tasks : b.park.k ≤ (b.ask i).tasks)
    (parks : ∀ j, j < b.m → ∃ t, Permitted b.park (b.ask i) (b.f j).a t) :
    ∃ w ∈ writes b, w.src.1 = i ∧ RealBand b i d w.src.2 ∧
      ∀ k, k < b.m → RealBand b i d k → (b.f k).a ≤ (b.f w.src.2).a := by
  obtain ⟨j,mem,hj,z,ok,win⟩ := four_cover a hi hd ex
  obtain ⟨t,st⟩ := parks _ hj
  exact ⟨push b (i,j) t,write_iff.mpr ⟨i,j,mem,⟨ok,by omega,tasks⟩,t,st,rfl⟩,rfl,z,win⟩

-- One saturated layer. taken counts the centre and the selected side whites.
-- depth is the sum of their side depths. site checks the actual board.
structure Move where
  park : Bool
  taken : Nat
  depth : Int

def z (u : Move) : Int := if u.park then 1 else 0
def nextA (k a : Int) (u : Move) := if u.park then k-2 else a-1
def advance (x : State) (u : Move) : State :=
  let k := x.a+x.l
  let a := nextA k x.a u
  let debt := x.b-u.taken
  ⟨a,k-a,debt,x.c+u.depth+4*z u+k+debt⟩

abbrev Site := Int → Move → Prop

-- length, initial and final available count, total paid items, absolute price, stops.
inductive Plan (site : Site) (k start : Int) : Int → Int → Int → Int → Int → Prop
  | nil : Plan site k start 0 start 0 0 0
  | snoc {d a count bill t : Int} (u : Move)
      (prev : Plan site k start d a count bill t)
      (atSite : site d u) (stock : 1+z u ≤ a) :
      Plan site k start (d+1) (nextA k a u) (count+u.taken)
        (bill+d*u.taken+u.depth) (t+z u)

def Closed (site : Site) (Run : Int → State → Prop) : Prop :=
  ∀ d x u, Run d x → site d u → 1+z u ≤ x.a → 0 < x.b-u.taken → Run (d+1) (advance x u)

theorem realize {site : Site} {Run : Int → State → Prop} {x : State}
    {k d a count bill t : Int} (closed : Closed site Run) (entry : Run 0 x)
    (fixed : x.a+x.l=k) (plan : Plan site k x.a d a count bill t) (pos : 0 < x.b-count) :
    Run d ⟨a,k-a,x.b-count,x.c+d*(k+(x.b-count))+bill+4*t⟩ := by
  induction plan with
  | nil =>
    have eq : k-x.a=x.l := by omega
    simpa [eq] using entry
  | @snoc d a count bill t u prev site fuel ih =>
    have q := ih (by omega)
    have s := closed _ _ _ q site fuel (by dsimp only; omega)
    dsimp only [advance] at s
    rw [show a+(k-a)=k by omega, show x.b-count-(u.taken:Int)=x.b-(count+u.taken) by omega] at s
    have e : x.c+d*(k+(x.b-count))+bill+4*t+u.depth+4*z u+k+(x.b-(count+u.taken)) =
        x.c+(d+1)*(k+(x.b-(count+u.taken)))+(bill+d*u.taken+u.depth)+4*(t+z u) := by
      rw [Int.add_mul,Int.one_mul,show k+(x.b-(count+u.taken))=k+(x.b-count)-u.taken by omega,
        Int.mul_sub]
      omega
    rw [e] at s
    exact s

-- A compositional interface to an external Run, quantified over all legal
-- item counts and permitted parking choices, independent of selection.
def Layout (b : Batch) (site : Site) : Prop :=
  ∀ i j, i < b.n → j < b.m → ∀ m : Int, 0 ≤ m → m ≤ (b.ask i).g →
    ∀ t, Permitted b.park (b.ask i) (b.f j).a t →
    Plan site b.park.k (b.f j).a (b.ask i).d (avail b.park (b.ask i) (b.f j).a t)
      ((b.ask i).H+m) ((b.ask i).F+(b.ask i).G m) t

theorem reachable {site : Site} {Run : Int → State → Prop} (a : Input b)
    (lay : Layout b site) (closed : Closed site Run) (init : ∀ j, j < b.m → Run 0 (b.f j))
    (m : w ∈ writes b) : Run (b.ask w.src.1).d w.state := by
  obtain ⟨i,j,mem,fit,t,ok,rfl⟩ := write_iff.mp m
  obtain ⟨hi,hj,_⟩ := callback_filter a mem
  let r := b.ask i
  let x := b.f j
  let y := r.u-back r x
  have eq : r.H+amount r x (back r x) = x.b-y := by unfold y amount; omega
  have plan := lay i j hi hj _ fit.1.1 fit.1.2 t ok
  change Plan site b.park.k x.a r.d (avail b.park r x.a t)
    (r.H+amount r x (back r x)) (r.F+r.G (amount r x (back r x))) t at plan
  rw [eq] at plan
  have f : x.a+x.l=b.park.k := a.fixed j hj
  have pos : 0 < y := positive (a.cells _ _ hi hj)
  have out := realize closed (init j hj) f plan (by change 0 < x.b-(x.b-y);omega)
  change Run r.d ⟨_,_,x.b-(x.b-y),x.c+r.d*(b.park.k+(x.b-(x.b-y)))+
    (r.F+r.G (amount r x (back r x)))+4*t⟩ at out
  rw [show x.b-(x.b-y)=y by omega,← Int.add_assoc (x.c+_) r.F,← f] at out
  dsimp only [push,realCost]
  rw [a.fixed j hj] at out
  rw [a.fixed j hj]
  exact out

#print axioms write_iff
#print axioms positive
#print axioms write_sound
#print axioms writes_cover
#print axioms realize
#print axioms reachable
end Bridge
