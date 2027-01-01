import Reach
import Schedule
import MergeRank
import Last
namespace Bridge
open Round2

-- Array obligations of a single call before compression, deque or selection.
structure Arrays (b : Batch) : Prop where
  fixed : ∀ j, j < b.m → (b.f j).a + (b.f j).l = b.park.k
  costs : ∀ j, j < b.m → Word (b.f j).c
  chain : 3 < b.m → 2 < b.n → Chain b
  rows : ∀ i, i < b.n →
    let r := b.ask i
    0 < r.u ∧ (r.virt = true → r.u = 32+(v r : Int)) ∧ v r ≤ r.w ∧
    KernelOn r.G 0 r.g slope ∧ KernelOn r.W 0 r.w slope ∧
    (∀ t : Int, 0 ≤ t → t ≤ r.g → Word (r.G t)) ∧
    (∀ t : Int, 0 ≤ t → t ≤ r.w → Word (r.W t)) ∧
    (r.virt = true → ∀ z : Int, 0 ≤ z → z ≤ (r.g+r.w : Nat) → Frontier r z (r.cnt z))

theorem from_arrays {b : Batch} (a : Arrays b) : Input b := by
  refine ⟨?_,a.fixed,a.chain⟩
  intro i j hi hj
  obtain ⟨pos,u,sz,g,w,gw,ww,f⟩ := a.rows i hi
  exact ⟨pos,u,sz,g,w,a.costs _ hj,gw,ww,fun h => merge_rank g w ww (f h) _⟩

theorem batchRows_ok {b : Batch} (a : Arrays b) :
    (frames b).map Frame.src = (selected b).calls ∧
    (selected b).probes ≤ 37*b.n + 25*b.m ∧
    (writes b).length ≤ 16*b.n ∧
    (∀ i, (forRow b i).length ≤ 16) ∧
    (∀ i d, i < b.n → d < 4 → Feasible b i →
      ∃ j, (i,j) ∈ (selected b).calls ∧ j < b.m ∧ RealBand b i d j ∧
        valid (b.ask i) (b.f j) (back (b.ask i) (b.f j)) ∧
        ∀ k, k < b.m → RealBand b i d k → (b.f k).a ≤ (b.f j).a) ∧
    (∀ site Run, Layout b site → Closed site Run → (∀ j, j < b.m → Run 0 (b.f j)) →
      ∀ w ∈ writes b, Run (b.ask w.src.1).d w.state) := by
  have h := from_arrays a
  obtain ⟨p,_,t,u⟩ := write_bounds h
  exact ⟨(frame_order b).1,p,t,u,fun _ _ => four_cover h,
    fun _ _ layout closed init _ m => reachable h layout closed init m⟩

#print axioms from_arrays
#print axioms batchRows_ok
end Bridge
