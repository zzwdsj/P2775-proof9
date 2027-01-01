import ParkTable
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}

structure Axis (T : RootedTree) (y s h : Nat) : Prop where
  vy : T.valid y
  bound : h≤T.dep y
  top : ascent T y h=s
  ne : s≠T.root

theorem RearSpan.axis (d : RearSpan T y s h A) (ne : s≠T.root) : Axis T y s h :=
  ⟨d.start,d.limit,d.top,ne⟩

def liftStop (h : Nat) (e : ParkEntry) : ParkEntry := (h+e.1,e.2)
def joinStops (h : Nat) (P Q : List ParkEntry) := P ++ Q.map (liftStop h)
def Good (T : RootedTree) (y : Nat) := ValidParks T.cutTree (ascent T y) (T.dep y) 0

namespace Axis
variable (d : Axis T y s h)
include d
theorem vs : T.valid s := d.top ▸ (ascent_level d.vy d.bound).1
theorem dep : T.dep s + h=T.dep y := by
  have e := (ascent_level d.vy d.bound).2
  rwa [d.top] at e
theorem path (j : Nat) : ascent T y (h+j)=ascent T s j := by
  induction j with
  | zero => exact d.top
  | succ j ih => rw [← Nat.add_assoc,ascent,ih,ascent]

theorem proj (v : Nat) : level T s v=level T y v-h := by
  have b := d.dep
  have sp := ascent_spine d.vy
  have other := ascent_spine d.vs
  have a : 0<T.dep s := by have := T.depth_step s d.vs d.ne; omega
  have bound : level T s v≤T.dep s := by
    have le := project_bound T.cutTree.cuts (ascent T s 0) (ascent T s (T.dep s)) v
    rw [other.geodesic 0 _ (by omega) (by omega),Nat.sub_zero] at le
    exact le
  have big : level T y v≤T.dep y := by
    have le := project_bound T.cutTree.cuts (ascent T y 0) (ascent T y (T.dep y)) v
    rw [sp.geodesic 0 _ (by omega) (by omega),Nat.sub_zero] at le
    exact le
  have cut : ∀ j, 0<j → j≤T.dep s → (j≤level T s v ↔ h+j≤level T y v) := by
    intro j lo hi
    unfold level
    have eq := projection_branch sp (j:=h+j) (by omega) (by omega) v
    rw [show h+j-1=h+(j-1) by omega,d.path,d.path] at eq
    exact (projection_branch other lo hi v).trans eq.symm
  by_cases lt : level T s v < level T y v-h
  · have := cut (level T y v-h) (by omega) (by omega)
    omega
  by_cases gt : level T y v-h < level T s v
  · have := cut (level T s v) (by omega) bound
    omega
  omega

theorem parking (lo : 0<i) :
    Parking T.cutTree (ascent T y) (T.dep y) (h+i) z ↔
    Parking T.cutTree (ascent T s) (T.dep s) i z := by
  have dep := d.dep
  constructor
  · intro a
    have lt := a.interior
    refine ⟨lo,by omega,by rw [← d.path]; exact a.edge,?_,?_⟩
    · rw [← d.path,show h+(i-1)=h+i-1 by omega]; exact a.offLeft
    · rw [← d.path,← Nat.add_assoc]; exact a.offRight
  · intro a
    have lt := a.interior
    refine ⟨by omega,by omega,by rw [d.path]; exact a.edge,?_,?_⟩
    · rw [show h+i-1=h+(i-1) by omega,d.path]; exact a.offLeft
    · rw [Nat.add_assoc,d.path]; exact a.offRight

theorem join (pk : Good T y P) (rear : ∀ e∈P, e.1≤h) (q : Good T s Q) :
    Good T y (joinStops h P Q) := by
  constructor
  · intro e he
    rcases List.mem_append.mp he with a|a
    · exact pk.1 e a
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp a
    obtain ⟨lo,p⟩ := q.1 _ m
    exact ⟨Nat.add_pos_right _ lo,(d.parking lo).mpr p⟩
  · apply List.pairwise_append.mpr
    refine ⟨pk.2,List.pairwise_map.mpr (q.2.imp ?_),?_⟩
    · intro e f lt
      exact Nat.add_lt_add_left lt h
    · intro e me f mf
      obtain ⟨f,m,rfl⟩ := List.mem_map.mp mf
      have := rear _ me
      have := (q.1 _ m).1
      change e.1<h+f.1
      omega
end Axis
-- CHECKPOINT Axis.proj 从两条真实上行主链的投影切口证明前方层号平移，join 合并两段合法停车。
#print axioms Axis.proj
#print axioms Axis.join

theorem Axis.split (d : Axis T y s h) (pk : Good T y P) :
    ∃ R Q, P=joinStops h R Q ∧ Good T y R ∧ (∀ e∈R, e.1≤h) ∧ Good T s Q := by
  induction P with
  | nil => exact ⟨[],[],rfl,by simp [Good,ValidParks],by simp,by simp [Good,ValidParks]⟩
  | cons e P ih =>
    have tail : Good T y P := ⟨fun f m => pk.1 f (.tail _ m),(List.pairwise_cons.mp pk.2).2⟩
    obtain ⟨R,Q,eq,r,lo,q⟩ := ih tail
    have lt := (List.pairwise_cons.mp pk.2).1
    by_cases b : e.1≤h
    · refine ⟨e::R,Q,by rw [eq]; rfl,⟨?_,List.pairwise_cons.mpr ⟨?_,r.2⟩⟩,?_,q⟩
      · intro f m
        rcases List.mem_cons.mp m with rfl|m
        · exact pk.1 _ (.head _)
        · exact r.1 _ m
      · intro f m
        exact lt _ (by rw [eq]; exact List.mem_append_left _ m)
      · intro f m
        rcases List.mem_cons.mp m with rfl|m
        · exact b
        · exact lo _ m
    have nil : R=[] := by
      cases R with
      | nil => rfl
      | cons f R =>
        have := lt f (by rw [eq]; exact .head _)
        have := lo f (.head _)
        omega
    subst R
    let a : ParkEntry := (e.1-h,e.2)
    have lift : liftStop h a=e := Prod.ext (show h+(e.1-h)=e.1 by omega) rfl
    have pos : 0<a.1 := Nat.sub_pos_of_lt (by omega)
    refine ⟨[],a::Q,by rw [eq]; simp [joinStops,lift],r,lo,⟨?_,List.pairwise_cons.mpr ⟨?_,q.2⟩⟩⟩
    · intro f m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨pos,(d.parking pos).mp (by
          change Parking _ _ _ (liftStop h _).1 (liftStop h _).2
          rw [lift]
          exact (pk.1 _ (.head _)).2)⟩
      · exact q.1 _ m
    · intro f m
      have b := lt (liftStop h f) (by rw [eq]; exact List.mem_map.mpr ⟨_,m,rfl⟩)
      change e.1<h+f.1 at b
      change e.1-h<f.1
      omega

#print axioms Axis.split

end P2775Temporal
