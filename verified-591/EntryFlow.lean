import PreparedBudget
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n : Nat} {A B : Holes} {p : PairList Nat}
abbrev Region := Nat → Bool
def volume (T : RootedTree) (A : Holes) (R : Region) :=
  T.vertices.countP (fun x => A x && R x)

theorem same_points {l r : List Nat} (nl : l.Nodup) (nr : r.Nodup)
    (eq : ∀ x, x∈l ↔ x∈r) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact .nil
    | cons x r => have := eq x; simp at this
  | cons x l ih =>
    have mem := (eq x).mp (.head _)
    have perm := List.perm_cons_erase mem
    have n := List.nodup_cons.mp (perm.nodup_iff.mp nr)
    refine (List.Perm.cons x (ih (List.nodup_cons.mp nl).2 n.2 ?_)).trans perm.symm
    intro z
    have h := (eq z).trans perm.mem_iff
    by_cases e : z=x
    · subst z; simp [(List.nodup_cons.mp nl).1,n.1]
    · simpa [e] using h

theorem volume_split {l : List Nat} (va : ValidHoles T.cutTree A) (nd : l.Nodup)
    (hl : ∀ x, x∈l ↔ A x=true ∧ B x=false) (R : Region) :
    volume T A R = l.countP R + volume T (fun x => A x && B x) R := by
  have perm : l.Perm (T.vertices.filter (fun x => A x && !B x)) := by
    apply same_points nd (List.filter_sublist.nodup T.nd)
    intro x
    simp only [hl,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true']
    exact ⟨fun h => ⟨va x h.1,h⟩,fun h => h.2⟩
  rw [List.Perm.countP_eq R perm,List.countP_filter]
  unfold volume
  dsimp only
  induction T.vertices with
  | nil => simp
  | cons x l ih =>
    cases a : A x <;> cases b : B x <;> cases r : R x <;>
      simp [List.countP_cons,a,b,r] <;> omega


theorem Delta.flow (h : Delta A B p) (va : ValidHoles T.cutTree A)
    (vb : ValidHoles T.cutTree B) (R : Region) :
    volume T A R + (dst p).countP R = volume T B R + (src p).countP R := by
  have x := volume_split va h.well.sources h.sources R
  have y := volume_split (B:=A) vb h.well.targets
    (fun z => (h.targets z).trans and_comm) R
  rw [show (fun x => B x && A x) = (fun x => A x && B x) from
    funext fun _ => Bool.and_comm _ _] at y
  omega

theorem Delta.balance (h : Delta A B p) (va : ValidHoles T.cutTree A)
    (vb : ValidHoles T.cutTree B) (R : Region)
    (same : ∀ e∈p, R e.1=true ↔ R e.2=true) :
    volume T A R = volume T B R := by
  have eq : (src p).countP R = (dst p).countP R := by
    simp only [src,dst,List.countP_map]
    exact List.countP_congr same
  have := h.flow va vb R
  omega

def net (a b : Nat) := a-b+(b-a)

theorem cut_net (R : Region) (p : PairList Nat) :
    net ((src p).countP R) ((dst p).countP R) ≤ cost (sep R) p := by
  induction p with
  | nil => simp [src,dst,net,cost]
  | cons e p ih =>
    obtain ⟨x,y⟩ := e
    unfold net src dst at *
    simp only [List.countP_map] at ih
    cases a : R x <;> cases b : R y <;>
      simp [List.countP_cons,cost,sep,a,b] <;> omega


theorem cost_cut_cons (R : Region) (L : List Region) (p : PairList Nat) :
    cost (dist (R::L)) p = cost (sep R) p + cost (dist L) p := by
  induction p with
  | nil => simp [cost]
  | cons e p ih => cases e; simp only [cost,ih]; simp only [dist]; omega


def cutBill (T : RootedTree) (A B : Holes) (R : Region) :=
  net (volume T A R) (volume T B R)

theorem Delta.cut_bound (h : Delta A B p) (va : ValidHoles T.cutTree A)
    (vb : ValidHoles T.cutTree B) (L : List Region) :
    (L.map (cutBill T A B)).sum ≤ cost (dist L) p := by
  induction L with
  | nil => simp
  | cons R L ih =>
    have bal := h.flow va vb R
    have b := cut_net R p
    simp only [List.map_cons,List.sum_cons,cost_cut_cons]
    apply Nat.add_le_add _ ih
    unfold cutBill net
    unfold net at b
    omega

theorem Delta.tree_bill (h : Delta A B p) (va : ValidHoles T.cutTree A)
    (vb : ValidHoles T.cutTree B) :
    ((T.vertices.filter (· != T.root)).map
      (fun x => cutBill T A B (T.safeSide x))).sum ≤ cost T.cutTree.distance p := by
  simpa only [RootedTree.safeCuts,List.map_map,Function.comp_def] using
    h.cut_bound va vb T.safeCuts

#print axioms Delta.tree_bill
#print axioms Delta.balance
end P2775Temporal
