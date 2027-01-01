import TreeMatch
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

-- M includes one target at w for each loan. Y lists only genuine initial tasks.
-- R contains the strictly delayed, positive-level task releases.
structure Matrix (T : RootedTree) (s : Nat) (Q : List ParkEntry) (E : Holes)
    (u k : List Nat) (c : Nat) (M R : PairList Nat) (Y : List Nat) : Prop where
  initND : (src M).Nodup
  stock : ∀ x∈src M, E x=true ∧ 0<level T s x
  targets : (dst M).Perm (List.replicate c (T.par s)++Y)
  relND : (src R).Nodup
  release : ∀ e∈R, Tasks T s Q e.1 ∧ 0<level T s e.1 ∧
    ∃ j∈layers Q, level T s e.1<j ∧ j<level T s e.2
  cover : Covers (Tasks T s Q) ((u++k)++(Y++dst R))
  waitFor : ∀ x∈k, Delayed T s Q x

def matrixPrice (T : RootedTree) (s : Nat) (u k : List Nat) (M R : PairList Nat) :=
  cost T.cutTree.distance M + cost T.cutTree.distance R +
    weight (T.cutTree.distance (T.par s)) u + weight (T.cutTree.distance (T.par s)) k

def tagged (b : Bool) (M : PairList Nat) : List Wire :=
  M.map fun e => ((b,e.1),e.2)
def anchors (s : Nat) (xs : List Nat) : PairList Nat := xs.map (fun x => (x,s))

variable {M R : PairList Nat} {u k Y X : List Nat} {F : List Wire} {b : List Supply} {c : Nat}

theorem tag_lists (a : Bool) (M : PairList Nat) :
    (tagged a M).map Prod.fst=(src M).map (Prod.mk a) ∧
    (tagged a M).map Prod.snd=dst M := by
  simp [tagged,src,dst,List.map_map,Function.comp_def]
#print axioms tag_lists

theorem tag_price (T : RootedTree) (a : Bool) (M : PairList Nat) :
    travel T (tagged a M)=cost T.cutTree.distance M := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    cases e
    exact congrArg (_ + ·) ih
#print axioms tag_price

theorem loan_lists (w : Nat) (xs : List Nat) :
    src (anchors w xs)=xs ∧ dst (anchors w xs)=List.replicate xs.length w := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    exact ⟨congrArg (x :: ·) ih.1,by rw [List.length_cons,List.replicate_succ]; exact congrArg (w :: ·) ih.2⟩
#print axioms loan_lists

theorem loan_price (T : RootedTree) (w : Nat) (xs : List Nat) :
    cost T.cutTree.distance (anchors w xs)=depthSum T w (xs.map (Prod.mk false)) := by
  rw [← loanWires_cost,← tag_price T false]
  simp [tagged,anchors,loanWires,List.map_map,Function.comp_def]
#print axioms loan_price

theorem origin_nd (X Y : List Nat) :
    (X.map (Prod.mk false) ++ Y.map (Prod.mk true)).Nodup ↔ X.Nodup ∧ Y.Nodup := by
  simp only [List.Nodup,List.pairwise_append,List.pairwise_map,ne_eq,Prod.mk.injEq]
  simp
#print axioms origin_nd

theorem split_tags (F : List Wire) :
    ∃ M R, F.Perm (tagged false M ++ tagged true R) := by
  induction F with
  | nil => exact ⟨[],[],.nil⟩
  | cons e F ih =>
    obtain ⟨M,R,h⟩ := ih
    obtain ⟨⟨a,x⟩,z⟩ := e
    cases a with
    | false => exact ⟨(x,z)::M,R,.cons _ h⟩
    | true => exact ⟨M,(x,z)::R,(List.Perm.cons _ h).trans List.perm_middle.symm⟩
#print axioms split_tags

theorem peel_anchors (h : (dst M).Perm (List.replicate c x++Y)) :
    ∃ X L, X.length=c ∧ M.Perm (anchors x X ++ L) ∧ (dst L).Perm Y := by
  induction c generalizing M with
  | zero => exact ⟨[],M,rfl,.refl _,h⟩
  | succ c ih =>
    rw [List.replicate_succ,List.cons_append] at h
    obtain ⟨w,L,e⟩ := pull_dst (h.mem_iff.mpr (.head _))
    have eq : (x::dst L).Perm (x::(List.replicate c x++Y)) := (e.map Prod.snd).symm.trans h
    obtain ⟨Z,P,len,r,dst'⟩ := ih (List.Perm.cons_inv eq)
    exact ⟨w::Z,P,by simp [len],e.trans (.cons _ r),dst'⟩
#print axioms peel_anchors

end Scan
end P2775Temporal
