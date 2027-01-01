import PrimitiveRealization

namespace P2775Tree
open P2775Trace P2775Concrete

-- Ordinary finite rooted tree input: parent links are well founded
-- and every non-root parent is another valid vertex. Depth is a
-- convenient certificate obtainable from the rooted adjacency list.
structure RootedTree where
  vertices : List Nat
  nd : vertices.Nodup
  root : Nat
  root_mem : root∈vertices
  par : Nat→Nat
  dep : Nat→Nat
  root_depth : dep root=0
  parent_mem : ∀ x∈vertices, x≠root → par x∈vertices
  depth_step : ∀ x∈vertices, x≠root → dep x=dep (par x)+1

def RootedTree.valid (T : RootedTree) (x : Nat) : Prop := x∈T.vertices
def RootedTree.edge (T : RootedTree) (x y : Nat) : Prop :=
  T.valid x ∧ T.valid y ∧
    ((x≠T.root ∧ T.par x=y) ∨ (y≠T.root ∧ T.par y=x))

def ancFuel (par : Nat→Nat) : Nat→Nat→List Nat
  | 0,x => [x]
  | n+1,x => x::ancFuel par n (par x)

def RootedTree.anc (T : RootedTree) (x : Nat) : List Nat := ancFuel T.par (T.dep x) x

theorem RootedTree.anc_root (T : RootedTree) : T.anc T.root=[T.root] := by
  simp [RootedTree.anc,T.root_depth,ancFuel]

theorem RootedTree.anc_step (T : RootedTree) {x}
    (h : T.valid x) (hne : x≠T.root) : T.anc x=x::T.anc (T.par x) := by
  unfold RootedTree.anc
  rw [T.depth_step x h hne]
  rfl

theorem ancFuel_self (par : Nat→Nat) (d x : Nat) : x∈ancFuel par d x := by
  cases d <;> simp [ancFuel]

theorem RootedTree.anc_self (T : RootedTree) (x : Nat) : x∈T.anc x := ancFuel_self _ _ _

-- All ancestors are valid, and no strict ancestor has the same depth.
-- Also the entire ancestor chain of an ancestor is a suffix.
theorem ancestor_properties (T : RootedTree) {x} (hx : T.valid x) :
    ∀ y∈T.anc x, T.valid y ∧ T.dep y≤T.dep x ∧
      (T.dep y=T.dep x → y=x) ∧ (T.anc y).IsSuffix (T.anc x) := by
  have aux : ∀ n x, T.valid x → T.dep x≤n →
      ∀ y∈T.anc x, T.valid y ∧ T.dep y≤T.dep x ∧
        (T.dep y=T.dep x → y=x) ∧ (T.anc y).IsSuffix (T.anc x) := by
    intro n
    induction n with
    | zero =>
      intro x hx hd y hy
      by_cases he : x=T.root
      · subst x
        rw [T.anc_root] at hy
        have eq : y=T.root := by simpa using hy
        subst y
        exact ⟨hx,by omega,fun _=>rfl,⟨[],by simp⟩⟩
      · have hh := T.depth_step x hx he
        omega
    | succ n ih =>
      intro x hx hd y hy
      by_cases he : x=T.root
      · subst x
        rw [T.anc_root] at hy
        have eq : y=T.root := by simpa using hy
        subst y
        exact ⟨hx,by omega,fun _=>rfl,⟨[],by simp⟩⟩
      · have hp := T.parent_mem x hx he
        have hdep := T.depth_step x hx he
        rw [T.anc_step hx he] at hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact ⟨hx,by omega,fun _=>rfl,⟨[],by simp⟩⟩
        · rcases ih (T.par x) hp (by omega) y hy with ⟨hvalid,hle,hneq,hsuf⟩
          have suffix : (T.anc (T.par x)).IsSuffix (T.anc x) := ⟨[x],by rw [T.anc_step hx he];rfl⟩
          exact ⟨hvalid,by omega,fun h=>False.elim (by omega),hsuf.trans suffix⟩
  exact aux (T.dep x) x hx (by omega)

theorem ancestor_nested (T : RootedTree) {x y z} (hx : T.valid x)
    (hy : y∈T.anc x) (hz : z∈T.anc x) :
    y∈T.anc z ∨ z∈T.anc y := by
  have aux : ∀ n x, T.valid x → T.dep x≤n →
    ∀ y z, y∈T.anc x → z∈T.anc x → y∈T.anc z ∨ z∈T.anc y := by
    intro n
    induction n with
    | zero =>
      intro x hx hd y z hy hz
      have he : x=T.root := by
        by_cases h : x=T.root
        · exact h
        · have hh := T.depth_step x hx h; omega
      subst x
      rw [T.anc_root] at hy hz
      have ey : y=T.root := by simpa using hy
      have ez : z=T.root := by simpa using hz
      subst y; subst z
      exact .inl (T.anc_self T.root)
    | succ n ih =>
      intro x hx hd y z hy hz
      by_cases he : x=T.root
      · subst x
        rw [T.anc_root] at hy hz
        have ey : y=T.root := by simpa using hy
        have ez : z=T.root := by simpa using hz
        subst y; subst z
        exact .inl (T.anc_self T.root)
      · have hp := T.parent_mem x hx he
        have hdep := T.depth_step x hx he
        have hy' := hy
        have hz' := hz
        rw [T.anc_step hx he] at hy hz
        rcases List.mem_cons.mp hy with rfl|hy
        · exact .inr hz'
        · rcases List.mem_cons.mp hz with rfl|hz
          · exact .inl hy'
          · exact ih (T.par x) hp (by omega) y z hy hz
  exact aux (T.dep x) x hx (by omega) y z hy hz

def RootedTree.side (T : RootedTree) (u : Nat) : Side :=
  fun x => (T.anc x).contains u

def RootedTree.cuts (T : RootedTree) : List Side :=
  (T.vertices.filter (· != T.root)).map T.side

-- On invalid Nat indices use the root's ancestor chain. This keeps
-- the geometry universal over Nat without phantom branches.
def RootedTree.safeSide (T : RootedTree) (u : Nat) : Side :=
  fun x => if T.vertices.contains x then T.side u x else T.side u T.root

def RootedTree.safeCuts (T : RootedTree) : List Side :=
  (T.vertices.filter (· != T.root)).map T.safeSide

theorem safeSide_valid {T : RootedTree} {u x} (h : T.valid x) :
    T.safeSide u x=T.side u x := by
  change x∈T.vertices at h
  simp [RootedTree.safeSide,h]

theorem safeSide_true {T : RootedTree} {u x} (hu : u≠T.root)
    (h : T.safeSide u x=true) : T.valid x ∧ u∈T.anc x := by
  by_cases hx : T.valid x
  · exact ⟨hx,by rw [safeSide_valid hx] at h; exact List.contains_iff_mem.mp h⟩
  · unfold RootedTree.safeSide at h
    have hf : T.vertices.contains x=false := by simpa [List.contains_iff_mem] using hx
    rw [hf,if_neg (by simp)] at h
    simp [RootedTree.side,T.anc_root,hu] at h

theorem safeSide_of_mem {T : RootedTree} {u x} (hx : T.valid x) (h : u∈T.anc x) :
    T.safeSide u x=true := by
  rw [safeSide_valid hx]
  exact List.contains_iff_mem.mpr h

theorem rooted_compatible (T : RootedTree) : CompatibleCuts T.safeCuts := by
  intro s hs t ht
  rcases List.mem_map.mp hs with ⟨u,hu,rfl⟩
  rcases List.mem_map.mp ht with ⟨v,hv,rfl⟩
  have hu' := List.mem_filter.mp hu
  have hv' := List.mem_filter.mp hv
  have hun : u≠T.root := by simpa using hu'.2
  have hvn : v≠T.root := by simpa using hv'.2
  intro h
  rcases h with ⟨a,b,c,e,ha1,ha2,hb1,hb2,hc1,hc2,he1,he2⟩
  have ⟨hex,heu⟩ := safeSide_true hun he1
  have ⟨_,hev⟩ := safeSide_true hvn he2
  rcases ancestor_nested T hex heu hev with h|h
  · have ⟨hb,hbv⟩ := safeSide_true hvn hb2
    have hu_in := ((ancestor_properties T hb v hbv).2.2.2).subset h
    have hh := safeSide_of_mem hb hu_in
    rw [hh] at hb1; contradiction
  · have ⟨hc,hcu⟩ := safeSide_true hun hc1
    have hv_in := ((ancestor_properties T hc u hcu).2.2.2).subset h
    have hh := safeSide_of_mem hc hv_in
    rw [hh] at hc2; contradiction

theorem cut_separates {T : RootedTree} {u x y}
    (hu : u∈T.vertices) (hun : u≠T.root) (hx : T.valid x) (hy : T.valid y)
    (h1 : u∈T.anc x) (h2 : u∉T.anc y) :
    0<dist T.safeCuts x y := by
  have hmem : T.safeSide u∈T.safeCuts := List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,by simp [hun]⟩,rfl⟩
  have aux : ∀ (S : List Side) (s : Side), s∈S → sep s x y≤dist S x y := by
    intro S
    induction S with
    | nil => simp
    | cons s S ih =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · simp [dist]
      · have h := ih z hz; simp only [dist]; omega
  have hh := aux T.safeCuts (T.safeSide u) hmem
  have hfalse : T.safeSide u y=false := by
    rw [safeSide_valid hy]
    simp [RootedTree.side, List.contains_iff_mem,h2]
  simp [sep,safeSide_of_mem hx h1,hfalse] at hh
  omega

theorem rooted_separating (T : RootedTree) (x y : Nat) (hx : T.valid x) (hy : T.valid y)
    (hzero : dist T.safeCuts x y=0) : x=y := by
  by_cases eq : x=y
  · exact eq
  · have hxy : x∈T.anc y := by
      by_cases h : x∈T.anc y
      · exact h
      · by_cases hr : x=T.root
        · have hroot : ∀ n z, T.valid z→T.dep z≤n→T.root∈T.anc z := by
            intro n
            induction n with
            | zero =>
              intro z hz hd
              by_cases he : z=T.root
              · rw [he,T.anc_root]; simp
              · have hh := T.depth_step z hz he; omega
            | succ n ih =>
              intro z hz hd
              by_cases he : z=T.root
              · rw [he,T.anc_root]; simp
              · rw [T.anc_step hz he]
                exact List.mem_cons.mpr (.inr (ih _ (T.parent_mem z hz he) (by have := T.depth_step z hz he; omega)))
          exact False.elim (h (hr ▸ hroot (T.dep y) y hy (by omega)))
        · have hh := cut_separates hx hr hx hy (T.anc_self x) h
          omega
    have hyx : y∈T.anc x := by
      by_cases h : y∈T.anc x
      · exact h
      · by_cases hr : y=T.root
        · have hxdep := (ancestor_properties T hy x (hr ▸ hxy)).2.1
          rw [hr,T.root_depth] at hxdep
          by_cases he : x=T.root
          · exact False.elim (eq (he.trans hr.symm))
          · have hh := T.depth_step x hx he; omega
        · have hh := cut_separates hy hr hy hx (T.anc_self y) h
          rw [dist_symm T.safeCuts y x,hzero] at hh
          omega
    have h1 := ancestor_properties T hx y hyx
    have h2 := ancestor_properties T hy x hxy
    exact h2.2.2.1 (by omega)

def RootedTree.cutTree (T : RootedTree) : CutTree :=
  ⟨T.safeCuts,rooted_compatible T,T.valid,rooted_separating T⟩

#print axioms rooted_compatible
#print axioms rooted_separating

theorem parent_distance (T : RootedTree) {x} (hx : T.valid x) (hne : x≠T.root) :
    dist T.safeCuts x (T.par x)=1 := by
  have hp := T.parent_mem x hx hne
  have hdep := T.depth_step x hx hne
  have hn : x∉T.anc (T.par x) := by
    intro h; have hh := (ancestor_properties T hp x h).2.1; omega
  have hs : ∀ u, sep (T.safeSide u) x (T.par x)=(if u=x then 1 else 0) := by
    intro u
    rw [sep,safeSide_valid hx,safeSide_valid hp]
    unfold RootedTree.side
    rw [T.anc_step hx hne]
    by_cases h : u=x
    · subst u
      have hf : (T.anc (T.par x)).contains x=false := by simp [List.contains_iff_mem,hn]
      simp [hf,hn]
    · simp [h,Ne.symm h]
  have aux : ∀ L : List Nat, L.Nodup →
      dist (L.map T.safeSide) x (T.par x)=(if x∈L then 1 else 0) := by
    intro L
    induction L with
    | nil => simp [dist]
    | cons u L ih =>
      intro hd
      have hnd := List.nodup_cons.mp hd
      simp only [List.map_cons,dist,hs,ih hnd.2]
      by_cases h : u=x
      · subst u; simp [hnd.1]
      · simp [h,Ne.symm h]
  unfold RootedTree.safeCuts
  rw [aux _ ((List.filter_sublist).nodup T.nd)]
  simp [RootedTree.valid] at hx
  simp [hx,hne]

theorem rooted_edge_to_cut (T : RootedTree) {x y} (h : T.edge x y) : T.cutTree.edge x y := by
  refine ⟨h.1,h.2.1,?_⟩
  rcases h.2.2 with ⟨hne,rfl⟩|⟨hne,rfl⟩
  · exact parent_distance T h.1 hne
  · rw [dist_symm]; exact parent_distance T h.2.1 hne

theorem rooted_edge_symm {T : RootedTree} {x y} (h : T.edge x y) : T.edge y x :=
  ⟨h.2.1,h.1,h.2.2.symm⟩

theorem Walk.join {adj : Nat→Nat→Prop} {r u t l m}
    (h : Walk adj r l u) (j : Walk adj u m t) : Walk adj r (l++m) t := by
  induction h with
  | nil r => exact j
  | cons h tail ih => exact .cons h (ih j)

theorem Walk.reverse_exists {adj : Nat→Nat→Prop} (symm : ∀ x y, adj x y→adj y x)
    {r l t} (h : Walk adj r l t) : ∃ q, Walk adj t q r := by
  induction h with
  | nil r => exact ⟨[],.nil _⟩
  | @cons r v l t edge tail ih =>
    rcases ih with ⟨q,hq⟩
    exact ⟨q++[r],Walk.join hq (.cons (symm _ _ edge) (.nil _))⟩

theorem Walk.erase_loops {adj : Nat→Nat→Prop} {r l t} (h : Walk adj r l t) :
    ∃ q, Walk adj r q t ∧ (r::q).Nodup := by
  induction h with
  | nil r => exact ⟨[],.nil _,by simp⟩
  | @cons r v l t edge tail ih =>
    rcases ih with ⟨q,hq,hnd⟩
    by_cases h : r∈v::q
    · rcases walk_split_at hq h with ⟨p,m,eq,hp,hm,hps,hms⟩
      exact ⟨m,hm,hms.nodup hnd⟩
    · exact ⟨v::q,.cons edge hq,List.nodup_cons.mpr ⟨h,hnd⟩⟩

theorem Walk.map_edges {adj adj' : Nat→Nat→Prop}
    (imp : ∀ x y, adj x y→adj' x y) {r l t} (h : Walk adj r l t) : Walk adj' r l t := by
  induction h with
  | nil r => exact .nil _
  | cons edge tail ih => exact .cons (imp _ _ edge) ih

theorem parent_walk (T : RootedTree) {x : Nat} (hx : T.valid x) :
    ∃ l, Walk T.edge x l T.root := by
  have aux : ∀ n x, T.valid x → T.dep x≤n → ∃ l, Walk T.edge x l T.root := by
    intro n
    induction n with
    | zero =>
      intro x hx hd
      have h : x=T.root := by
        by_cases h : x=T.root
        · exact h
        · have hh := T.depth_step x hx h; omega
      subst x
      exact ⟨[],.nil _⟩
    | succ n ih =>
      intro x hx hd
      by_cases h : x=T.root
      · subst x
        exact ⟨[],.nil _⟩
      · have hp := T.parent_mem x hx h
        have hpdep := T.depth_step x hx h
        rcases ih (T.par x) hp (by omega) with ⟨l,hl⟩
        exact ⟨T.par x::l,.cons ⟨hx,hp,.inl ⟨h,rfl⟩⟩ hl⟩
  exact aux (T.dep x) x hx (by omega)

theorem actual_connected (T : RootedTree) {x y} (hx : T.valid x) (hy : T.valid y) :
    ∃ l, Walk T.edge x l y ∧ (x::l).Nodup := by
  rcases parent_walk T hx with ⟨p,hp⟩
  rcases parent_walk T hy with ⟨q,hq⟩
  rcases Walk.reverse_exists (fun _ _ h=>rooted_edge_symm h) hq with ⟨q',hq'⟩
  exact Walk.erase_loops (Walk.join hp hq')

theorem rooted_connected (T : RootedTree) : Connected T.cutTree := by
  intro x y hx hy
  rcases actual_connected T hx hy with ⟨l,h,hn⟩
  exact ⟨l,Walk.map_edges (fun _ _ h=>rooted_edge_to_cut T h) h,hn⟩

-- No false unit edges are introduced by the cut encoding. Any unit
-- cut-distance between valid vertices forces an actual one-edge path.
theorem cut_edge_to_rooted (T : RootedTree) {x y} (h : T.cutTree.edge x y) :
    T.edge x y := by
  rcases actual_connected T h.1 h.2.1 with ⟨l,hwalk,hnd⟩
  have hcut := Walk.map_edges (fun _ _ h=>rooted_edge_to_cut T h) hwalk
  have hlen := simple_is_geodesic hcut hnd
  have eq : l.length=1 := hlen.symm.trans h.2.2
  cases l with
  | nil => simp at eq
  | cons z l =>
    have he : l=[] := List.length_eq_zero_iff.mp (by change l.length+1=1 at eq; omega)
    subst l
    cases hwalk with
    | cons h1 h2 => cases h2; exact h1

theorem rooted_edge_eq (T : RootedTree) :
    T.cutTree.edge=T.edge := by
  funext x y
  exact propext ⟨cut_edge_to_rooted T,rooted_edge_to_cut T⟩

#print axioms parent_distance
#print axioms rooted_connected
#print axioms rooted_edge_eq

-- The branch at a parent towards its child agrees with the ordinary
-- rooted descendant test. The sole separating cut is the child's cut.
theorem child_branch (T : RootedTree) {x y : Nat}
    (hx : T.valid x) (hne : x≠T.root) (hy : T.valid y) :
    Branch T.safeCuts (T.par x) x y ↔ x∈T.anc y := by
  have hp := T.parent_mem x hx hne
  have hdep := T.depth_step x hx hne
  have hn : x∉T.anc (T.par x) := by
    intro h; have hh := (ancestor_properties T hp x h).2.1; omega
  have hdiff : ∀ u, u≠x→T.safeSide u x=T.safeSide u (T.par x) := by
    intro u h
    rw [safeSide_valid hx,safeSide_valid hp]
    simp [RootedTree.side,T.anc_step hx hne,h,Ne.symm h]
  have htrue : T.safeSide x x=true := safeSide_of_mem hx (T.anc_self x)
  have hfalse : T.safeSide x (T.par x)=false := by
    rw [safeSide_valid hp]; simp [RootedTree.side,List.contains_iff_mem,hn]
  have aux : ∀ L : List Nat, L.Nodup →
      dist (L.map T.safeSide) (T.par x) y + (if x∈L ∧ ¬x∈T.anc y then 1 else 0) =
      dist (L.map T.safeSide) x y + (if x∈L ∧ x∈T.anc y then 1 else 0) := by
    intro L
    induction L with
    | nil => simp [dist]
    | cons u L ih =>
      intro hd
      have hnd := List.nodup_cons.mp hd
      have hh := ih hnd.2
      simp only [List.map_cons,dist]
      by_cases he : u=x
      · subst u
        have hxL := hnd.1
        rw [sep,sep,htrue,hfalse,safeSide_valid hy]
        by_cases h : x∈T.anc y
        · have hcol : T.side x y=true := List.contains_iff_mem.mpr h
          rw [hcol]
          simp [h,hxL] at hh ⊢
          omega
        · have hcol : T.side x y=false := by simp [RootedTree.side,List.contains_iff_mem,h]
          rw [hcol]
          simp [h,hxL] at hh ⊢
          omega
      · have heq : sep (T.safeSide u) (T.par x) y=sep (T.safeSide u) x y := by
          unfold sep; rw [←hdiff u he]
        rw [heq]
        simp only [List.mem_cons,Ne.symm he,false_or]
        omega
  have hd := aux (T.vertices.filter (· != T.root)) ((List.filter_sublist).nodup T.nd)
  have hm : x∈T.vertices.filter (· != T.root) := List.mem_filter.mpr ⟨hx,by simp [hne]⟩
  unfold RootedTree.safeCuts Branch
  by_cases h : x∈T.anc y <;> simp [hm,h] at hd ⊢ <;> omega

-- An upward move from u to its parent stays closer to the target root.
-- A proper descendant's ancestors above its parent cannot be below
-- the child itself, which is used to exclude forbidden revisits.
theorem parent_not_below_child (T : RootedTree) {x : Nat} (hx : T.valid x)
    (hne : x≠T.root) : ¬Branch T.safeCuts (T.par x) x (T.par x) :=
  center_not_branch T.safeCuts _ _

#print axioms child_branch

open P2775Grammar

-- Once a canonical ascent leaves a child branch, the remaining
-- spine and all its side parks avoid the entire discarded subtree.
-- The induction preserves: prev is an ancestor of forbidden v and
-- u is the parent of prev.
theorem continue_leaves_subtree (T : RootedTree) {v prev u l}
    (hv : T.valid v)
    (c : Continue T.par T.root prev u l)
    (hprev : prev∈T.anc v) (prevNotRoot : prev≠T.root)
    (hpu : T.par prev=u)
    (hvalid : ∀ x∈u::l, T.valid x) :
    ∀ x∈u::l, v∉T.anc x := by
  induction c with
  | stop prev =>
    intro x hx
    have he : x=T.root := by simpa using hx
    subst x
    rw [T.anc_root]
    intro h
    have eq : v=T.root := by simpa using h
    subst v
    rw [T.anc_root] at hprev
    exact prevNotRoot (by simpa using hprev)
  | @step prev u k l hu park tail ih =>
    have hprevV := (ancestor_properties T hv prev hprev).1
    have hdepth := T.depth_step prev hprevV prevNotRoot
    rw [hpu] at hdepth
    have hprevDepth := (ancestor_properties T hv prev hprev).2.1
    have huV := hvalid u (by simp)
    have noU : v∉T.anc u := by
      intro h
      have hh := (ancestor_properties T huV v h).2.1
      omega
    have huAnc : u∈T.anc v := by
      have hp := (ancestor_properties T hv prev hprev).2.2.2
      have hh : u∈T.anc prev := by
        rw [T.anc_step hprevV prevNotRoot,hpu]
        exact List.mem_cons.mpr (.inr (T.anc_self _))
      exact hp.subset hh
    have htailV : ∀ x∈T.par u::l, T.valid x := by
      intro x hx
      apply hvalid x
      rw [List.append_assoc]
      exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr hx)))
    have hnTail := ih huAnc hu rfl htailV
    intro x hx
    rcases List.mem_cons.mp hx with he|he
    · rwa [he]
    · rw [List.append_assoc] at he
      rcases List.mem_append.mp he with h|h
      · cases park with
        | none => contradiction
        | some z hz hne =>
          simp at h
          rcases h with rfl|rfl
          · intro hvz
            have hzV := hvalid x hx
            have hdepZ := T.depth_step x hzV hz.1
            rw [hz.2] at hdepZ
            have hdepV := (ancestor_properties T hzV v hvz).2.1
            have eq1 : T.dep prev=T.dep v := by omega
            have eq2 : T.dep v=T.dep x := by omega
            have e1 := (ancestor_properties T hv prev hprev).2.2.1 eq1
            have e2 := (ancestor_properties T hzV v hvz).2.2.1 eq2
            exact hne (e2.symm.trans e1.symm)
          · exact noU
      · exact hnTail x h

#print axioms continue_leaves_subtree
end P2775Tree
