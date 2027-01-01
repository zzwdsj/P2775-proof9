import GroupProjection
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x : Nat} {A B : Holes} {p : PairList Nat}

variable {old blocked : List Nat} {f : Nat → Nat} {m : Nat}

theorem adjust_shape (nd : (old++blocked).Nodup) (cap : m ≤ old.length+blocked.length) :
    let b := adjustGroup f old blocked m
    b.holes.Nodup ∧ b.holes.length=m ∧ b.holes ⊆ old++blocked ∧
    b.holes.Pairwise (fun i j => f i ≤ f j) ∧
    ((b.holes ⊆ old ∧ weight f old = b.fee + weight f b.holes) ∨
     (old ⊆ b.holes ∧ weight f b.holes = weight f old + b.fee)) := by
  obtain ⟨no,nb,disj⟩ := List.pairwise_append.mp nd
  unfold adjustGroup
  split
  · rename_i out
    let j := old.length-m
    have perm := nearest_perm f old
    have sub : (nearest f old).drop j ⊆ old :=
      fun _ h => perm.subset (List.drop_subset _ _ h)
    refine ⟨(List.drop_sublist j _).nodup (perm.nodup_iff.mpr no),?_,
      fun _ h => List.mem_append.mpr (.inl (sub h)),(nearest_order f old).sublist
        (List.drop_sublist _ _),.inl ⟨sub,?_⟩⟩
    · dsimp only
      rw [List.length_drop,perm.length_eq]
      omega
    · dsimp only
      rw [← weight_append,List.take_append_drop]
      exact weight_perm perm.symm f
  · rename_i inc
    let add := (nearest f blocked).take (m-old.length)
    have perm := nearest_perm f (old++add)
    have sub : add ⊆ blocked :=
      fun _ h => (nearest_perm f blocked).subset (List.take_subset _ _ h)
    have na : add.Nodup := (List.take_sublist _ _).nodup
      ((nearest_perm f blocked).nodup_iff.mpr nb)
    have size : add.length=m-old.length := by
      unfold add
      rw [List.length_take,(nearest_perm _ _).length_eq]
      omega
    refine ⟨perm.nodup_iff.mpr (List.pairwise_append.mpr
      ⟨no,na,fun i hi j hj => disj i hi j (sub hj)⟩),?_,?_,nearest_order _ _,
      .inr ⟨fun i hi => perm.mem_iff.mpr (List.mem_append.mpr (.inl hi)),?_⟩⟩
    · change (nearest f (old++add)).length=m
      rw [perm.length_eq,List.length_append,size]
      omega
    · intro z hz
      exact List.mem_append.mpr ((List.mem_append.mp (perm.subset hz)).imp_right fun g => sub g)
    · exact (weight_perm perm f).trans (weight_append f old add)

theorem point_partition (T : RootedTree) (A : Holes) (R : Region) :
    (points T A R ++ points T (fun z => !A z) R).Perm (T.vertices.filter R) := by
  have p := List.filter_append_perm A (T.vertices.filter R)
  simpa only [points,List.filter_filter] using p

theorem choice_shape (T : RootedTree) (A : Holes) (R : Region) (r : Nat)
    (cap : m ≤ T.vertices.countP R) :
    let b := groupChoice T A R r m
    let f := T.cutTree.distance r
    let old := points T A R
    b.holes.Nodup ∧ b.holes.length=m ∧ b.holes ⊆ T.vertices.filter R ∧
    b.holes.Pairwise (fun i j => f i ≤ f j) ∧
    ((b.holes ⊆ old ∧ weight f old = b.fee + weight f b.holes) ∨
     (old ⊆ b.holes ∧ weight f b.holes = weight f old + b.fee)) := by
  have p := point_partition T A R
  rw [List.countP_eq_length_filter,← p.length_eq,List.length_append] at cap
  obtain ⟨nd,len,sub,order,shape⟩ := adjust_shape (f:=T.cutTree.distance r)
    (p.nodup_iff.mpr (List.filter_sublist.nodup T.nd)) cap
  exact ⟨nd,len,fun _ h => p.subset (sub h),order,shape⟩

#print axioms choice_shape

theorem group_toll_out {R : Region} (T : RootedTree) (r : Nat)
    (no : ∀ e∈p, R e.2=false) :
    cost (groupToll T R r) p = weight (T.cutTree.distance r) ((src p).filter R) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    obtain ⟨i,j⟩ := e
    have hj : R j=false := no _ (.head _)
    have eq := ih (fun z hz => no z (.tail _ hz))
    cases hi : R i <;>
      simp only [groupToll,cost,hi,hj,src,List.map_cons,List.filter_cons,weight,
        List.sum_cons,Bool.false_eq_true,if_false,if_true,Nat.zero_add] at eq ⊢ <;> rw [eq]

theorem group_toll_in {R : Region} (T : RootedTree) (r : Nat)
    (no : ∀ e∈p, R e.1=false) :
    cost (groupToll T R r) p = weight (T.cutTree.distance r) ((dst p).filter R) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    obtain ⟨i,j⟩ := e
    have hi : R i=false := no _ (.head _)
    have eq := ih (fun z hz => no z (.tail _ hz))
    cases hj : R j <;>
      simp only [groupToll,cost,hi,hj,dst,List.map_cons,List.filter_cons,weight,
        List.sum_cons,Bool.false_eq_true,if_false,if_true,Nat.zero_add] at eq ⊢ <;> rw [eq]

theorem filtered_nil {R : Region} {l : List Nat} (no : ∀ z∈l, R z=false) :
    l.filter R=[] := List.filter_eq_nil_iff.mpr fun z hz => by simp [no z hz]

theorem Delta.choice_fee {R : Region} {r : Nat} (h : Delta A B p)
    (va : ValidHoles T.cutTree A) (vb : ValidHoles T.cutTree B)
    (cap : m ≤ T.vertices.countP R)
    (eq : (points T B R).Perm (groupChoice T A R r m).holes) :
    cost (groupToll T R r) p = (groupChoice T A R r m).fee := by
  let f := T.cutTree.distance r
  let c := points T (fun z => A z && B z) R
  let b := groupChoice T A R r m
  have old : weight f (points T A R) = weight f c + weight f ((src p).filter R) :=
    (weight_perm (points_split va h.well.sources h.sources R) f).trans (weight_append _ _ _)
  have q := points_split (B:=A) vb h.well.targets (fun z => (h.targets z).trans and_comm) R
  rw [show (fun z => B z && A z) = (fun z => A z && B z) from
    funext fun _ => Bool.and_comm _ _] at q
  have new : weight f b.holes = weight f c + weight f ((dst p).filter R) :=
    (weight_perm (eq.symm.trans q) f).trans (weight_append _ _ _)
  have shape := (choice_shape T A R r cap).2.2.2.2
  change cost _ _ = b.fee
  rcases shape with ⟨sub,fee⟩|⟨sub,fee⟩
  · have no : ∀ z∈dst p, R z=false := by
      intro z hz
      apply Bool.eq_false_iff.mpr
      intro g
      obtain ⟨a,k⟩ := (h.targets z).mp hz
      have zold := sub (eq.subset (List.mem_filter.mpr ⟨vb z k,(Bool.and_eq_true _ _).mpr ⟨k,g⟩⟩))
      exact Bool.noConfusion (a.symm.trans ((Bool.and_eq_true _ _).mp (List.mem_filter.mp zold).2).1)
    rw [group_toll_out T r (fun e he => no e.2 (List.mem_map.mpr ⟨e,he,rfl⟩))]
    rw [filtered_nil no,show weight f []=0 by rfl] at new
    change weight f (points T A R) = b.fee + weight f b.holes at fee
    change weight f _ = b.fee
    omega
  · have no : ∀ z∈src p, R z=false := by
      intro z hz
      apply Bool.eq_false_iff.mpr
      intro g
      obtain ⟨a,k⟩ := (h.sources z).mp hz
      have znew := eq.mem_iff.mpr (sub (List.mem_filter.mpr
        ⟨va z a,(Bool.and_eq_true _ _).mpr ⟨a,g⟩⟩))
      exact Bool.noConfusion (k.symm.trans ((Bool.and_eq_true _ _).mp (List.mem_filter.mp znew).2).1)
    rw [group_toll_in T r (fun e he => no e.1 (List.mem_map.mpr ⟨e,he,rfl⟩))]
    rw [filtered_nil no,show weight f []=0 by rfl] at old
    change weight f b.holes = weight f (points T A R) + b.fee at fee
    change weight f _ = b.fee
    omega

#print axioms Delta.choice_fee

end P2775Temporal
