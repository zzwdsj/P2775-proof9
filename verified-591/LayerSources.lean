import LayerDebit
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

def lost (T : RootedTree) (s : Nat) (A E : Holes) (i : Nat) :=
  (sideHoles T s A i).filter fun x => !(E x)

theorem lost_seed (va : ValidHoles T.cutTree A) (hv : A v=true)
    (i : Nat) :
    lost T s A (seeded A (T.par s) v) i =
      if i=level T s v ∧ v≠ascent T s i then [v] else [] := by
  have idx := side_index va s i
  have nd : (lost T s A (seeded A (T.par s) v) i).Nodup := List.filter_sublist.nodup idx.unique
  have mem (x : Nat) : x∈lost T s A (seeded A (T.par s) v) i ↔
      x=v ∧ i=level T s v ∧ v≠ascent T s i := by
    rw [lost,List.mem_filter,idx.mem]
    by_cases h : x=v
    · subst x
      simp [seeded,shift,hv,eq_comm]
    · constructor
      · rintro ⟨⟨f,_,_⟩,b⟩
        simp [seeded,shift,h,f] at b
      · exact fun k => (h k.1).elim
  split
  · rename_i h
    have perm : (lost T s A (seeded A (T.par s) v) i).Perm [v] :=
      same_points nd (by simp) (by intro x; rw [mem,List.mem_singleton]; exact ⟨And.left,fun e => ⟨e,h⟩⟩)
    simpa using perm
  · rename_i h
    exact List.eq_nil_iff_forall_not_mem.mpr fun x hx => h (mem x |>.mp hx).2
#print axioms lost_seed

theorem Debt.side (h : Debt T s A need E d j)
    (va : ValidHoles T.cutTree A) (lo : 0<i) (hp : p.give=giveAt j i) :
    (lost T s A E i).length=ds (row T s A i) p ∧
    weight (radial T s) (lost T s A E i)+p.give*(i-1)=(if i=j then d else 0) := by
  cases h with
  | none =>
    have no : lost T s A A i=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨m,b⟩ := List.mem_filter.mp hx
      simp [((side_index va s i).mem x |>.mp m).1] at b
    simp [no,ds,dc,hp,giveAt,show i≠0 by omega,weight]
  | @give v hw hv pos first =>
    rw [lost_seed va hv]
    by_cases e : i=level T s v
    · subst i
      by_cases same : v=ascent T s (level T s v)
      · have f : A (ascent T s (level T s v))=true := by rwa [← same]
        have r : radial T s v=0 := by
          unfold radial
          rw [← same]
          exact dist_diag _ _
        simp [ds,dc,row,hp,giveAt,f,hv,r,weight,same.symm]
      · have b : A (ascent T s (level T s v))=false :=
          Bool.eq_false_iff.mpr (fun a => same (first _ pos (Nat.le_refl _) a).symm)
        simp [ds,dc,row,hp,giveAt,b,same,weight,Nat.add_comm]
    · simp [ds,dc,hp,giveAt,e,weight]
#print axioms Debt.side

variable {F : List Wire} {u k : List Nat} {b : List Supply}

theorem plan_source (g : FrontPlan T s Q E F u k b) (m : (false,x)∈b++F.map Prod.fst) :
    E x=true ∧ 0<level T s x := by
  rcases List.mem_append.mp m with h|h
  · exact (g.borrow _ h).2
  · obtain ⟨e,he,eq⟩ := List.mem_map.mp h
    have a := (g.pair _ he).2
    rw [eq] at a
    exact a
#print axioms plan_source

theorem plan_center (vs : T.valid s) (g : FrontPlan T s Q E F u k b)
    (sel : Selected T s Q E F b) (lo : 0<i) (hi : i≤T.dep s) :
    (false,ascent T s i) ∈ b++F.map Prod.fst ↔ E (ascent T s i)=true := by
  refine ⟨fun h => (plan_source g h).1,fun h => sel _ h ?_ ?_⟩
  · rw [(center_level vs hi).1]; exact lo
  · exact List.mem_append_left _ (mainRange_mem.mpr ⟨i,lo,by omega,rfl⟩)
#print axioms plan_center

def picked (T : RootedTree) (s : Nat) (A : Holes) (i : Nat) (B : List Supply) :=
  (sideHoles T s A i).filter fun x => B.contains (false,x)

theorem plan_sides (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A)
    (h : Debt T s A need E d j) (g : FrontPlan T s Q E F u k b) (i x : Nat) :
    x ∈ picked T s A i (b++F.map Prod.fst) ↔
      (false,x)∈b++F.map Prod.fst ∧ level T s x=i ∧ x≠ascent T s i := by
  rw [picked,List.mem_filter,(side_index va s i).mem,List.contains_iff_mem]
  refine ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨?_,a.2⟩,a.1⟩⟩
  have f := (plan_source g a.1).1
  have ne : x≠T.par s := by
    have w : level T s (T.par s)=1 :=
      (center_level vs (i:=1) (by have := T.depth_step _ vs ns; omega)).1
    intro e
    have eq : i=1 := a.2.1.symm.trans (e ▸ w)
    exact a.2.2 (by rw [eq]; exact e)
  cases h with
  | none => exact f
  | @give v _ _ _ _ =>
    by_cases same : x=v
    · simp [seeded,shift,same] at f
    · simpa [seeded,shift,same,ne] using f
#print axioms plan_sides

theorem plan_prefix (va : ValidHoles T.cutTree A) (h : Debt T s A need E d j)
    (g : FrontPlan T s Q E F u k b) (lo : 0<i) (hp : p.give=giveAt j i)
    (hm : p.m=(picked T s A i (b++F.map Prod.fst)).length) :
    p.m+ds (row T s A i) p ≤ (row T s A i).side.length ∧
    ((row T s A i).side.take (p.m+ds (row T s A i) p)).sum + p.give*(i-1) ≤
      weight (radial T s) (picked T s A i (b++F.map Prod.fst)) + (if i=j then d else 0) := by
  let U := picked T s A i (b++F.map Prod.fst)
  let D := lost T s A E i
  have idx := (side_index va s i).unique
  have nd : (U++D).Nodup := by
    refine List.pairwise_append.mpr ⟨List.filter_sublist.nodup idx,
      List.filter_sublist.nodup idx,?_⟩
    intro x mx y my e
    subst y
    have f := (plan_source g (List.contains_iff_mem.mp (List.mem_filter.mp mx).2)).1
    have nf := (List.mem_filter.mp my).2
    simp [f] at nf
  have sub : U++D ⊆ sideHoles T s A i := by
    intro x m
    rcases List.mem_append.mp m with l|l <;> exact (List.mem_filter.mp l).1
  obtain ⟨cap,price⟩ := side_min va nd sub
  obtain ⟨sz,cost⟩ := h.side va lo hp
  change p.m=U.length at hm
  change D.length=_ at sz
  change weight _ D + _ = _ at cost
  rw [List.length_append,← hm,sz] at cap price
  rw [weight_append] at price
  refine ⟨cap,?_⟩
  rw [← cost,← Nat.add_assoc]
  exact Nat.add_le_add_right price _
#print axioms plan_prefix

end Scan
end P2775Temporal
