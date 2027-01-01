import AdjustedEntries
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j : Nat} {A B : Holes} {p : PairList Nat}

def prefixUse (T : RootedTree) (A : Holes) (R : Region) (r m k : Nat) :=
  weight (T.cutTree.distance r) ((groupChoice T A R r m).holes.take k)

theorem TollWitness.joint_bound {l} (t : TollWitness T A B u y l)
    (va : ValidHoles T.cutTree A) (vb : ValidHoles T.cutTree B)
    (vy : T.valid y) (hy : limb T u y y=true) (byy : B y=true)
    {G I : List Nat} (ng : G.Nodup) (ni : I.Nodup)
    (sg : G ⊆ points T B (siblings T u y)) (si : I ⊆ points T B (interior T u y)) :
    let m := volume T B (limb T u y)
    let g := volume T B (siblings T u y)
    adjustPrice T A u y m g + prefixUse T A (siblings T u y) u g G.length +
      prefixUse T A (interior T u y) y (m-1) I.length ≤
    innerBill T A B l + weight (T.cutTree.distance u) G + weight (T.cutTree.distance y) I := by
  obtain ⟨p,del,_,fee⟩ := t
  have g := del.nearest_joint va vb _ u ng sg
  have i := del.nearest_joint va vb _ y ni si
  have eq : volume T B (limb T u y)-1=volume T B (interior T u y) := by
    rw [interior_volume vy hy,byy]
    simp
  dsimp only [adjustPrice,prefixUse] at g i ⊢
  rw [eq,fee]
  omega

#print axioms TollWitness.joint_bound

theorem y_depth {L : List Nat} (sub : ∀ z∈L, limb T u y z=true) :
    weight (T.cutTree.distance u) L = weight (T.cutTree.distance y) L + L.length := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    have eq : T.cutTree.distance u z=T.cutTree.distance y z+1 := limb_true.mp (sub _ (.head _))
    have tail := ih fun a ha => sub a (.tail _ ha)
    simp only [weight,List.map_cons,List.sum_cons,List.length_cons,eq] at tail ⊢
    omega

theorem choose_interior {Y : List Nat} (nd : Y.Nodup)
    (sub : Y ⊆ points T B (limb T u y)) :
    ∃ I : List Nat, I.Nodup ∧ I ⊆ points T B (interior T u y) ∧
      I.length=Y.length-1 ∧
      weight (T.cutTree.distance y) I + Y.length ≤ weight (T.cutTree.distance u) Y := by
  rw [y_depth (fun z hz => ((Bool.and_eq_true _ _).mp
    (List.mem_filter.mp (sub hz)).2).2)]
  have inside : ∀ z∈Y, z≠y → z∈points T B (interior T u y) := by
    intro z hz ne
    have g := sub hz
    simpa [points,interior,minusRegion,ne] using g
  by_cases h : y∈Y
  · have perm := List.perm_cons_erase h
    obtain ⟨no,n⟩ := List.nodup_cons.mp (perm.nodup_iff.mp nd)
    refine ⟨Y.erase y,n,fun z hz => inside z (List.mem_of_mem_erase hz)
      (fun e => no (e ▸ hz)),?_,?_⟩
    · rw [perm.length_eq]; simp
    · unfold weight
      rw [weight_perm perm]
      simp [CutTree.distance,dist_diag]
  cases Y with
  | nil => exact ⟨[],by simp,by simp,rfl,Nat.le_refl _⟩
  | cons z Y =>
    refine ⟨Y,(List.nodup_cons.mp nd).2,fun a ha => inside a (.tail _ ha)
      (fun e => h (e ▸ List.mem_cons_of_mem z ha)),by simp,?_⟩
    simp only [weight,List.map_cons,List.sum_cons]
    omega

theorem TollWitness.full_bound {l} (t : TollWitness T A B u y l)
    (va : ValidHoles T.cutTree A) (vb : ValidHoles T.cutTree B)
    (vy : T.valid y) (hy : limb T u y y=true) (byy : B y=true)
    {G Y : List Nat} (ng : G.Nodup) (ny : Y.Nodup)
    (sg : G ⊆ points T B (siblings T u y)) (sy : Y ⊆ points T B (limb T u y)) :
    let m := volume T B (limb T u y)
    let g := volume T B (siblings T u y)
    adjustPrice T A u y m g + prefixUse T A (siblings T u y) u g G.length +
      (prefixUse T A (interior T u y) y (m-1) (Y.length-1) + Y.length) ≤
    innerBill T A B l + weight (T.cutTree.distance u) G + weight (T.cutTree.distance u) Y := by
  obtain ⟨I,ni,si,len,le⟩ := choose_interior ny sy
  have b := t.joint_bound va vb vy hy byy ng ni sg si
  dsimp only at b ⊢
  rw [len] at b
  omega

#print axioms TollWitness.full_bound
end P2775Temporal
