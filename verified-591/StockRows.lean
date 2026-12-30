import EntryInterface
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}
variable {R U K I F : List Wire} {D : Holes}

def supplyCode (b : Supply) := 2*b.2 + b.1.toNat
theorem supplyCode_inj {b c : Supply} (eq : supplyCode b=supplyCode c) : b=c := by
  obtain ⟨p,x⟩ := b
  obtain ⟨q,z⟩ := c
  cases p <;> cases q <;> simp [supplyCode] at eq ⊢ <;> omega

def rankStock (T : RootedTree) (s : Nat) (l : List Supply) :=
  l.mergeSort (fun b c => decide (T.cutTree.distance s b.2 ≤ T.cutTree.distance s c.2))

theorem rank_perm (T : RootedTree) (s : Nat) (l : List Supply) :
    (rankStock T s l).Perm l := List.mergeSort_perm _ _

theorem rank_best {l w : List Supply} (T : RootedTree) (s : Nat)
    (nd : w.Nodup) (nl : l.Nodup) (sub : l ⊆ w) :
    l.length ≤ w.length ∧ depthSum T s ((rankStock T s w).take l.length) ≤ depthSum T s l := by
  let f := fun n => T.cutTree.distance s (n/2)
  have eq : ∀ b, f (supplyCode b)=T.cutTree.distance s b.2 := by
    rintro ⟨b,z⟩
    cases b <;> simp [f,supplyCode] <;> congr 1 <;> omega
  have inj : ∀ r : List Supply, r.Nodup → (r.map supplyCode).Nodup :=
    fun _ h => List.pairwise_map.mpr (h.imp fun ne e => ne (supplyCode_inj e))
  have perm := rank_perm T s w
  have ord : ((rankStock T s w).map supplyCode).Pairwise (fun a b => f a≤f b) := by
    apply List.pairwise_map.mpr
    have order := List.sorted_mergeSort
      (le:=fun b c : Supply => decide (T.cutTree.distance s b.2 ≤ T.cutTree.distance s c.2))
      (by intro i j k; simp; omega) (by intro i j; simp; omega) w
    exact order.imp (by intro a b h; rw [eq,eq]; exact of_decide_eq_true h)
  have small : l.map supplyCode ⊆ (rankStock T s w).map supplyCode := by
    intro z m
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
    exact List.mem_map.mpr ⟨_,perm.mem_iff.mpr (sub ha),rfl⟩
  have nr := inj _ (perm.nodup_iff.mpr nd)
  have size := (split_subset (inj l nl) nr small).length_eq
  rw [List.length_append,List.length_map,List.length_map,perm.length_eq] at size
  have best := prefix_minimal ord nr (inj l nl) small
  rw [List.length_map,← List.map_take] at best
  exact ⟨by omega,by simpa only [depthSum,weight,List.map_map,Function.comp_def,eq] using best⟩

def stockPool (T : RootedTree) : List Supply :=
  T.vertices.map (Prod.mk false) ++ T.vertices.map (Prod.mk true)

theorem pool_ok (T : RootedTree) : (stockPool T).Nodup ∧ ∀ b, b∈stockPool T ↔ T.valid b.2 := by
  constructor
  · simp [stockPool,List.Nodup,List.pairwise_append,List.pairwise_map,show
      T.vertices.Pairwise (fun a b => ¬a=b) from T.nd]
  · rintro ⟨b,x⟩
    change _ ↔ x∈T.vertices
    cases b <;> simp [stockPool]

def StockTest (T : RootedTree) (y h : Nat) (P : List ParkEntry) (A : Holes)
    (R : List Wire) (flag : Bool) (b : Supply) :=
  b∉R.map Prod.fst ∧ RearStock T y h P A b ∧ (Unlocked T y P b ↔ flag=true)

noncomputable def rowStock (T : RootedTree) (y h : Nat) (P : List ParkEntry) (A : Holes)
    (R : List Wire) (flag : Bool) := by
  classical
  exact (stockPool T).filter fun b => decide (StockTest T y h P A R flag b)

theorem row_ok (axis : Axis T y s h) (pk : Good T y P) (va : ValidHoles T.cutTree A)
    (R : List Wire) (flag : Bool) :
    (rowStock T y h P A R flag).Nodup ∧
    ∀ b, b∈rowStock T y h P A R flag ↔ StockTest T y h P A R flag b := by
  classical
  refine ⟨List.filter_sublist.nodup (pool_ok T).1,?_⟩
  intro b
  rw [rowStock,List.mem_filter,decide_eq_true_eq,(pool_ok T).2]
  refine ⟨And.right,fun m => ⟨?_,m⟩⟩
  have a := m.2.1.2
  split at a
  · rcases a with init|(⟨i,_,hi,e⟩|hpark)
    · exact va _ init.1
    · rw [e]; exact (ascent_spine axis.vy).valid i (Nat.le_trans hi axis.bound)
    · obtain ⟨e,me,eq⟩ := List.mem_map.mp hpark
      rw [← eq]; exact (pk.1 _ me).2.edge.2.1
  · exact va _ a.1

-- CHECKPOINT row_ok 与 rank_best 从停车付款后剩余的带标记供应构造两表，证明按到 s 的费用取前缀最小。
#print axioms rank_best
#print axioms row_ok

noncomputable def pickStock (T : RootedTree) (y s h : Nat) (P : List ParkEntry) (A : Holes)
    (R : List Wire) (flag : Bool) (k : Nat) :=
  (rankStock T s (rowStock T y h P A R flag)).take k

theorem pick_best (axis : Axis T y s h) (pk : Good T y P) (va : ValidHoles T.cutTree A)
    (R : List Wire) (flag : Bool) {l : List Supply} (nd : l.Nodup)
    (ok : ∀ b∈l, StockTest T y h P A R flag b) :
    let q := pickStock T y s h P A R flag l.length
    q.Nodup ∧ q.length=l.length ∧ depthSum T s q ≤ depthSum T s l ∧
      ∀ b∈q, StockTest T y h P A R flag b := by
  obtain ⟨nw,mw⟩ := row_ok axis pk va R flag
  obtain ⟨cap,le⟩ := rank_best T s nw nd (fun b m => (mw b).mpr (ok _ m))
  have perm := rank_perm T s (rowStock T y h P A R flag)
  exact ⟨(List.take_sublist _ _).nodup (perm.nodup_iff.mpr nw),
    by simp only [pickStock,List.length_take,perm.length_eq,Nat.min_eq_left cap],
    le,fun b m => (mw b).mp (perm.subset (List.take_subset _ _ m))⟩

theorem RearPlan.sorted {a l : List Supply} {c : List Nat}
    (g : RearPlan T y h P A R a l c) (axis : Axis T y s h) (pk : Good T y P)
    (va : ValidHoles T.cutTree A) :
    let u := pickStock T y s h P A R true a.length
    let t := pickStock T y s h P A R false l.length
    RearPlan T y h P A R u t c ∧ u.length=a.length ∧ t.length=l.length ∧
      rearPrice T s R u t c ≤ rearPrice T s R a l c := by
  obtain ⟨nr,nd,dis⟩ := nodup_append_iff.mp g.distinct
  obtain ⟨na,nl,_⟩ := nodup_append_iff.mp nd
  obtain ⟨nu,lu,bu,mu⟩ := pick_best axis pk va R true na (by
    intro b m
    exact ⟨fun t => dis b t b (List.mem_append_left _ m) rfl,(g.ready _ m).1,
      iff_of_true (g.ready _ m).2 rfl⟩)
  obtain ⟨nt,lt,bt,mt⟩ := pick_best axis pk va R false nl (by
    intro b m
    exact ⟨fun t => dis b t b (List.mem_append_right _ m) rfl,(g.locked _ m).1,
      iff_of_false (g.locked _ m).2 (by decide)⟩)
  refine ⟨⟨?_,g.tasks,g.pair,fun b m => ⟨(mu _ m).2.1,(mu _ m).2.2.mpr rfl⟩,
    fun b m => ⟨(mt _ m).2.1,fun u => Bool.noConfusion ((mt _ m).2.2.mp u)⟩⟩,lu,lt,?_⟩
  · refine nodup_append_iff.mpr ⟨nr,nodup_append_iff.mpr ⟨nu,nt,?_⟩,?_⟩
    · rintro b mb z mz rfl
      exact Bool.noConfusion ((mt _ mz).2.2.mp ((mu _ mb).2.2.mpr rfl))
    · rintro b mb z mz rfl
      rcases List.mem_append.mp mz with m|m
      · exact (mu _ m).1 mb
      · exact (mt _ m).1 mb
  · dsimp only [rearPrice]
    omega

-- CHECKPOINT RearPlan.sorted 固定实际后方内部弧及借入目标，重新取两张表的有序前缀，费用不增、互异与覆盖不变。
#print axioms RearPlan.sorted

end P2775Temporal
