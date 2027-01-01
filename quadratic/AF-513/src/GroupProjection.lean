import GroupExchange
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x : Nat} {A B : Holes} {p : PairList Nat}

def points (T : RootedTree) (A : Holes) (R : Region) :=
  T.vertices.filter (fun z => A z && R z)

def internalPairs (R : Region) (p : PairList Nat) :=
  p.filter (fun e => R e.1 && R e.2)
def leavingPairs (R : Region) (p : PairList Nat) :=
  p.filter (fun e => R e.1 && !R e.2)
def enteringPairs (R : Region) (p : PairList Nat) :=
  p.filter (fun e => !R e.1 && R e.2)

theorem points_split {l : List Nat} (va : ValidHoles T.cutTree A)
    (nd : l.Nodup) (diff : ∀ z, z∈l ↔ A z=true ∧ B z=false) (R : Region) :
    (points T A R).Perm (points T (fun z => A z && B z) R ++ l.filter R) := by
  apply same_points (List.filter_sublist.nodup T.nd)
  · apply List.pairwise_append.mpr
    refine ⟨List.filter_sublist.nodup T.nd,List.filter_sublist.nodup nd,?_⟩
    intro i hi j hj e
    subst j
    have yes := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hi).2).1
    exact Bool.noConfusion (yes.2.symm.trans ((diff i).mp (List.mem_filter.mp hj).1).2)
  intro z
  simp only [points,List.mem_append,List.mem_filter,Bool.and_eq_true,diff]
  constructor
  · rintro ⟨v,g,h⟩
    cases b : B z with
    | true => exact .inl ⟨v,⟨g,rfl⟩,h⟩
    | false => exact .inr ⟨⟨g,rfl⟩,h⟩
  · rintro (⟨v,⟨g,_⟩,h⟩|⟨⟨g,_⟩,h⟩)
    · exact ⟨v,g,h⟩
    · exact ⟨va z g,g,h⟩

theorem sources_split (R : Region) (p : PairList Nat) :
    ((src p).filter R).Perm (src (internalPairs R p) ++ src (leavingPairs R p)) := by
  have h := (List.filter_append_perm (fun e : Pair => R e.2)
    (p.filter (fun e => R e.1))).symm.map Prod.fst
  simpa only [List.map_append,List.filter_filter,src,internalPairs,leavingPairs,List.filter_map,
    Function.comp_def,Bool.and_comm] using h

theorem targets_split (R : Region) (p : PairList Nat) :
    ((dst p).filter R).Perm (dst (internalPairs R p) ++ dst (enteringPairs R p)) := by
  have h := (List.filter_append_perm (fun e : Pair => R e.1)
    (p.filter (fun e => R e.2))).symm.map Prod.snd
  simpa only [List.map_append,List.filter_filter,dst,internalPairs,enteringPairs,List.filter_map,
    Function.comp_def] using h

def Delta.projectGroup (h : Delta A B p) (va : ValidHoles T.cutTree A)
    (vb : ValidHoles T.cutTree B) (R : Region) :
    GroupMove (points T A R) (points T B R) (points T (fun z => !A z) R) where
  same := points T (fun z => A z && B z) R
  internal := internalPairs R p
  incoming := dst (enteringPairs R p)
  outgoing := src (leavingPairs R p)
  before := by
    rw [List.append_assoc]
    exact (points_split va h.well.sources h.sources R).trans ((sources_split R p).append_left _)
  after := by
    have g := points_split (B:=A) vb h.well.targets (fun z => (h.targets z).trans and_comm) R
    rw [show (fun z => B z && A z) = (fun z => A z && B z) from
      funext fun _ => Bool.and_comm _ _] at g
    rw [List.append_assoc]
    exact g.trans ((targets_split R p).append_left _)
  vacant := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hp,hb⟩ := List.mem_filter.mp he
    have f := (h.ends hp).2
    exact List.mem_filter.mpr ⟨vb _ f.2,(Bool.and_eq_true _ _).mpr
      ⟨by simp [f.1],((Bool.and_eq_true _ _).mp hb).2⟩⟩
  distinctOld := List.filter_sublist.nodup T.nd
  distinctNew := List.filter_sublist.nodup T.nd
  distinctBlocked := List.filter_sublist.nodup T.nd

#print axioms Delta.projectGroup

def groupToll (T : RootedTree) (R : Region) (r i j : Nat) :=
  if R i then
    if R j then T.cutTree.distance i j else T.cutTree.distance r i
  else if R j then T.cutTree.distance r j else 0

theorem group_toll_eq (T : RootedTree) (R : Region) (r : Nat) (p : PairList Nat) :
    cost (groupToll T R r) p =
      cost T.cutTree.distance (internalPairs R p) +
      weight (T.cutTree.distance r) (src (leavingPairs R p)) +
      weight (T.cutTree.distance r) (dst (enteringPairs R p)) := by
  induction p with
  | nil => simp [cost,weight,src,dst,leavingPairs,enteringPairs,internalPairs]
  | cons e p ih =>
    obtain ⟨i,j⟩ := e
    cases hi : R i <;> cases hj : R j <;>
      simp [weight,groupToll,cost,src,dst,internalPairs,leavingPairs,enteringPairs,hi,hj] at ih ⊢ <;>
      omega

-- This is Branches.adjust on vertex lists, sorted by depth with ties allowed.
structure Adjusted where
  fee : Nat
  holes : List Nat

def adjustGroup (f : Nat → Nat) (old blocked : List Nat) (m : Nat) : Adjusted :=
  if m ≤ old.length then
    let l := nearest f old
    let n := old.length-m
    ⟨weight f (l.take n),l.drop n⟩
  else
    let add := (nearest f blocked).take (m-old.length)
    ⟨weight f add,nearest f (old++add)⟩

theorem GroupMove.adjust_le {old new blocked used : List Nat}
    (m : GroupMove old new blocked) {f : Nat → Nat} {d : Nat → Nat → Nat}
    (lip : ∀ i j, f i ≤ d i j + f j) (nu : used.Nodup) (sub : used ⊆ new) :
    let best := adjustGroup f old blocked new.length
    best.fee + weight f (best.holes.take used.length) ≤ m.fee d f + weight f used := by
  unfold adjustGroup
  split
  · exact m.export_bound lip nu sub (by assumption)
  · exact m.import_bound lip nu sub (by omega)

def groupChoice (T : RootedTree) (A : Holes) (R : Region) (r m : Nat) :=
  adjustGroup (T.cutTree.distance r) (points T A R) (points T (fun z => !A z) R) m

theorem Delta.nearest_joint {used : List Nat} (h : Delta A B p)
    (va : ValidHoles T.cutTree A) (vb : ValidHoles T.cutTree B)
    (R : Region) (r : Nat) (nu : used.Nodup) (sub : used ⊆ points T B R) :
    let best := groupChoice T A R r (volume T B R)
    best.fee + weight (T.cutTree.distance r) (best.holes.take used.length) ≤
      cost (groupToll T R r) p + weight (T.cutTree.distance r) used := by
  have lip : ∀ i j, T.cutTree.distance r i ≤ T.cutTree.distance i j + T.cutTree.distance r j := by
    intro i j
    have z := dist_triangle T.cutTree.cuts r j i
    rw [dist_symm _ j i,Nat.add_comm] at z
    exact z
  rw [volume,List.countP_eq_length_filter,group_toll_eq]
  exact (h.projectGroup va vb R).adjust_le lip nu sub

#print axioms Delta.nearest_joint

end P2775Temporal
