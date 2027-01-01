import AFParameterTotal
namespace AFParameterArms
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open AFParamEntry StaticPoolBounds
variable {T : RootedTree}

-- Tag each depth by the child vertex. C++ tags by its adjacency-array slot;
-- Adj.child_list guarantees this renaming is one-to-one.
def tagged (G : Scan.Adj T) (A : Holes) (u : Nat) : List (Nat×Nat) :=
  (G.kids u).flatMap fun y => (G.collect A T.vertices.length y 1).map (fun d=>(y,d))
def column (G : Scan.Adj T) (A : Holes) (u : Nat) :=
  (tagged G A u).mergeSort (fun x y=>decide (x.2≤y.2))
def other (y : Nat) (x : Nat×Nat) : Bool := x.1!=y

theorem tag_filter (G : Scan.Adj T) (A : Holes) (u y : Nat) :
    ((tagged G A u).filter (other y)).map Prod.snd=G.peerDepths A u y := by
  unfold tagged Adj.peerDepths Adj.peers
  induction G.kids u with
  | nil=>rfl
  | cons z zs ih=>
    simp only [List.flatMap_cons,List.filter_append,List.map_append,List.filter_cons]
    by_cases eq:z=y
    · subst z
      simp [other,ih]
    · simp [List.filter_map,other,Function.comp_def,eq,ih]

theorem column_perm (G : Scan.Adj T) (A : Holes) (u y : Nat) :
    (((column G A u).filter (other y)).map Prod.snd).Perm (G.peerDepths A u y) := by
  have p:=List.mergeSort_perm (tagged G A u) (fun x y=>decide (x.2≤y.2))
  change (column G A u).Perm _ at p
  rw [←tag_filter G A u y]
  exact (p.filter (other y)).map _

theorem rejected_tag (G : Scan.Adj T) (A : Holes) (u y : Nat)
    (nd:(G.kids u).Nodup) (m:y∈G.kids u) :
    StaticPoolBounds.rejected (other y) (tagged G A u)=(G.collect A T.vertices.length y 1).length := by
  unfold StaticPoolBounds.rejected tagged
  generalize G.kids u=ys at nd m ⊢
  induction ys with
  | nil=>simp at m
  | cons z zs ih=>
    rw [List.nodup_cons] at nd
    simp only [List.flatMap_cons,List.filter_append,List.length_append]
    by_cases eq:z=y
    · subst z
      have hz : ((zs.flatMap fun z => (G.collect A T.vertices.length z 1).map (fun d=>(z,d))).filter
                fun x=> !(other y x)).length=0 := by
        rw [List.length_eq_zero_iff]
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hm
        obtain ⟨hx,hg⟩:=List.mem_filter.mp hm
        obtain ⟨z,zm,xm⟩:=List.mem_flatMap.mp hx
        obtain ⟨d,dm,rfl⟩:=List.mem_map.mp xm
        have q:z≠y:=by intro e;subst z;exact nd.1 zm
        simp [other,q] at hg
      rw [hz]
      simp [List.filter_map,other,Function.comp_def]
    · have ym:= (List.mem_cons.mp m).resolve_left (Ne.symm eq)
      have h:=ih nd.2 ym
      rw [h]
      simp [List.filter_map,other,Function.comp_def,eq]

theorem column_reject (G : Scan.Adj T) (A : Holes) {u y : Nat}
    (vu:T.valid u) (my:y∈G.kids u) :
    StaticPoolBounds.rejected (other y) (column G A u)=(G.collect A T.vertices.length y 1).length := by
  have p:=List.mergeSort_perm (tagged G A u) (fun x y=>decide (x.2≤y.2))
  unfold column StaticPoolBounds.rejected
  rw [(p.filter (fun x=> !(other y x))).length_eq]
  exact rejected_tag G A u y (G.child_list vu).nd my

-- Two signed colors cover the entire excluded child, including its root.
theorem exclude_mass (G : Scan.Adj T) (A : Holes) {u y : Nat}
    (vu:T.valid u) (nu:u≠T.root) (my:y∈G.kids u) :
    StaticPoolBounds.rejected (other y) (column G A u)+StaticPoolBounds.rejected (other y) (column G (fun z=>!A z) u)
      =T.vertices.countP (limb T u y) := by
  rw [column_reject G A vu my,column_reject G _ vu my]
  obtain ⟨vy,cy⟩:=(G.kid vu nu).mp my
  have h:=T.depth_step y vy cy.1
  rw [G.collect_spec A 1 vy cy.1 (by omega),G.collect_spec (fun z=>!A z) 1 vy cy.1 (by omega)]
  simp only [List.length_map,←List.countP_eq_length_filter]
  have p: (G.dfs T.vertices.length y).Perm (T.vertices.filter (limb T u y)) := by
    apply same_points (G.dfs_spec vy cy.1 (by omega)).1 (List.filter_sublist.nodup T.nd)
    intro x
    rw [(G.dfs_spec vy cy.1 (by omega)).2,List.mem_filter]
    exact and_congr_right fun vx => (in_limb vy cy vx).symm
  have f:=p.length_eq
  rw [←List.countP_eq_length_filter] at f
  have q : ∀ (xs:List Nat), xs.countP A+xs.countP (fun z=>!A z)=xs.length := by
    intro xs
    induction xs with
    | nil=>simp
    | cons a xs ih=>cases h:A a <;> simp [List.countP_cons,h] <;> omega
  rw [q,f]

-- Feasible m bounds exactly as enterBound; use signed integers for
-- H=start+nh-walls, so the negative cases are discarded rather than truncated.
def mLower (nh nw : Nat) (H : Int) := max 1 (H-(nh+nw:Int))
def mUpper (arm : Nat) (H : Int) := min H arm
def low (A : Holes) (y : Nat) (start nh nw : Nat) (H : Int) (fixed : Bool) :=
  if fixed then max (mLower nh nw H) start else mLower nh nw H
def high (A : Holes) (y : Nat) (start arm : Nat) (H : Int) (fixed : Bool) :=
  if fixed then min (mUpper arm H) start else mUpper arm H

theorem actual_window_range (nh nw arm start C : Nat) (H : Int) (fixed:Bool)
    (ok:(if fixed then max (mLower nh nw H) start else mLower nh nw H)≤
        (if fixed then min (mUpper arm H) start else mUpper arm H)) :
    let L:=if fixed then max (mLower nh nw H) start else mLower nh nw H
    let R:=if fixed then min (mUpper arm H) start else mUpper arm H
    let p:Pool:=⟨nh,nw,(H-R).toNat,(H-L).toNat,C+2⟩
    StaticPoolBounds.Valid p ∧ p.mhi-p.mlo≤arm := by
  dsimp only
  cases fixed <;> simp [mLower,mUpper] at ok ⊢
  all_goals unfold StaticPoolBounds.Valid; dsimp only; omega

-- A concrete seed chooses its origin and excluded child.
def site (s : Nat) : Seed→Nat×Nat
  | .child y | .probe y => (s,y)
  | .deep _ u y => (u,y)

theorem site_valid (G:Scan.Adj T) {s:Nat} (vs:T.valid s) (ns:s≠T.root)
    (z:Seed) (m:z∈afSeeds G s) :
    T.valid (site s z).1 ∧ (site s z).1≠T.root ∧ (site s z).2∈G.kids (site s z).1 := by
  rw [afSeeds_eq G vs ns] at m
  cases (G.cover vs ns z).mp m with
  | child vy _ cy=>exact ⟨vs,ns,(G.kid vs ns).mpr ⟨vy,cy⟩⟩
  | probe vy _ _ cy=>exact ⟨vs,ns,(G.kid vs ns).mpr ⟨vy,cy⟩⟩
  | @deep l u y a r d _ cy w _ =>
    have vv:=P2775Tree.Walk.valid_vertices w vs
    have vu:=vv u (by simp)
    have vy:=vv y (by simp)
    exact ⟨vu,deep_nonroot d,(G.kid vu (deep_nonroot d)).mpr ⟨vy,cy⟩⟩

theorem site_mass (T:RootedTree) (s:Nat) (z:Seed) :
    Scan.Phys.weight T s z=T.vertices.countP (limb T (site s z).1 (site s z).2) := by
  cases z <;> rfl

def makeWindow (G:Scan.Adj T) (A:Holes) (s C:Nat) (z:Seed) (H:Int) (fixed:Bool) : ArmWindow :=
  let u:=(site s z).1
  let y:=(site s z).2
  let v:=G.vectors A u y
  let nh:=v.gf.length
  let nw:=v.go.length
  let L:=if fixed then max (mLower nh nw H) v.y0 else mLower nh nw H
  let R:=if fixed then min (mUpper v.sizeY H) v.y0 else mUpper v.sizeY H
  ⟨z, if L≤R then ⟨nh,nw,(H-R).toNat,(H-L).toNat,C+2⟩ else ⟨nh,nw,0,0,0⟩,
   column G A u,column G (fun x=>!A x) u,y⟩

theorem make_window_ok (G:Scan.Adj T) (A:Holes) {s:Nat} (vs:T.valid s) (ns:s≠T.root)
    (C:Nat) (z:Seed) (zm:z∈afSeeds G s) (H:Int) (fixed:Bool) :
    (makeWindow G A s C z H fixed).ok T s C := by
  let u:=(site s z).1
  let y:=(site s z).2
  obtain ⟨vu,nu,my⟩:=site_valid G vs ns z zm
  change T.valid u at vu
  change u≠T.root at nu
  change y∈G.kids u at my
  let v:=G.vectors A u y
  let nh:=v.gf.length
  let nw:=v.go.length
  let L:=if fixed then max (mLower nh nw H) v.y0 else mLower nh nw H
  let R:=if fixed then min (mUpper v.sizeY H) v.y0 else mUpper v.sizeY H
  have hw: ((column G A u).filter (other y)).length=nh := by
    have e:=(column_perm G A u y).length_eq
    simp only [List.length_map] at e
    unfold nh v Adj.vectors ordered
    rw [(nearest_perm _ _).length_eq]
    exact e
  have hb: ((column G (fun x=>!A x) u).filter (other y)).length=nw := by
    have e:=(column_perm G (fun x=>!A x) u y).length_eq
    simp only [List.length_map] at e
    unfold nw v Adj.vectors ordered
    rw [(nearest_perm _ _).length_eq]
    exact e
  have mass:=exclude_mass G A vu nu my
  rw [←site_mass T s z] at mass
  have w: v.sizeY=Scan.Phys.weight T s z := by
    rw [site_mass]
    exact (G.vector_counts A vu nu my).2.2.1
  let p1:Pool:=⟨nh,nw,(H-R).toNat,(H-L).toNat,C+2⟩
  let p0:Pool:=⟨nh,nw,0,0,0⟩
  unfold ArmWindow.ok makeWindow
  change StaticPoolBounds.Valid (if L≤R then p1 else p0) ∧
    ((column G A u).filter (other y)).length=(if L≤R then p1 else p0).nh ∧
    ((column G (fun x=>!A x) u).filter (other y)).length=(if L≤R then p1 else p0).nw ∧
    StaticPoolBounds.rejected (other y) (column G A u)+StaticPoolBounds.rejected (other y) (column G (fun x=>!A x) u)≤Scan.Phys.weight T s z ∧
    (if L≤R then p1 else p0).mhi-(if L≤R then p1 else p0).mlo≤Scan.Phys.weight T s z ∧
    (if L≤R then p1 else p0).cap≤C+2
  by_cases ok:L≤R
  · have a:=actual_window_range nh nw v.sizeY v.y0 C H fixed ok
    simp [if_pos ok,hw,hb,mass,p1,←w]
    exact ⟨a.1,a.2⟩
  · simp [if_neg ok,hw,hb,mass,p0,StaticPoolBounds.Valid]

-- The production iterator visits actual seeds; duplicates only overcharge
-- if child and probe branches share the same physical Column.
def seedWindows (G:Scan.Adj T) (A:Holes) (s C:Nat) (H:Seed→Int) (fixed:Seed→Bool) :=
  (afSeeds G s).map fun z=>makeWindow G A s C z (H z) (fixed z)

theorem seed_windows_bound (G:Scan.Adj T) (A:Holes) {s:Nat} (vs:T.valid s) (ns:s≠T.root)
    (C:Nat) (H:Seed→Int) (fixed:Seed→Bool) :
    ((seedWindows G A s C H fixed).map ArmWindow.charge).sum≤66*T.vertices.length+12*T.vertices.length*C := by
  unfold seedWindows
  rw [List.map_map]
  simp only [Function.comp_def]
  have a:=map_sum_mono (afSeeds G s) _ (fun z=>8*Scan.Phys.weight T s z+4*C+14)
    (fun z zm=>arm_window_bill C _ (make_window_ok G A vs ns C z zm (H z) (fixed z)))
  simp only [Function.comp_def] at a
  rw [map_sum_add,map_sum_add,map_sum_mul,sum_const,sum_const] at a
  have w:=seed_weight_general G vs ns
  have t:=seeds_count G vs ns
  have c:=Nat.mul_le_mul_left (4*C) t
  have x : 4*C*(3*T.vertices.length)=12*T.vertices.length*C := by rw [show 12=4*3 by decide]; ac_rfl
  rw [x] at c
  omega

def fixedWindow (G:Scan.Adj T) (A:Holes) (s C y:Nat) : ArmWindow :=
  let v:=G.vectors A s y
  let nh:=v.gf.length
  let nw:=v.go.length
  ⟨.child y,⟨nh,nw,nh,nh,C+2⟩,column G A s,column G (fun x=>!A x) s,y⟩

theorem fixed_window_ok (G:Scan.Adj T) (A:Holes) {s:Nat} (vs:T.valid s) (ns:s≠T.root)
    (C y:Nat) (my:y∈G.kids s) : (fixedWindow G A s C y).ok T s C := by
  let v:=G.vectors A s y
  have hw: ((column G A s).filter (other y)).length=v.gf.length := by
    have e:=(column_perm G A s y).length_eq
    simp only [List.length_map] at e
    unfold v Adj.vectors ordered
    rw [(nearest_perm _ _).length_eq]
    exact e
  have hb: ((column G (fun x=>!A x) s).filter (other y)).length=v.go.length := by
    have e:=(column_perm G (fun x=>!A x) s y).length_eq
    simp only [List.length_map] at e
    unfold v Adj.vectors ordered
    rw [(nearest_perm _ _).length_eq]
    exact e
  have mass:=exclude_mass G A vs ns my
  unfold fixedWindow ArmWindow.ok
  change StaticPoolBounds.Valid _ ∧
    ((column G A s).filter (other y)).length=v.gf.length ∧
    ((column G (fun x=>!A x) s).filter (other y)).length=v.go.length ∧
    StaticPoolBounds.rejected (other y) (column G A s)+StaticPoolBounds.rejected (other y) (column G (fun x=>!A x) s)≤T.vertices.countP (limb T s y) ∧
    v.gf.length-v.gf.length≤T.vertices.countP (limb T s y) ∧ C+2≤C+2
  simp [StaticPoolBounds.Valid,hw,hb,mass]

theorem fixed_windows_bound (G:Scan.Adj T) (A:Holes) {s:Nat} (vs:T.valid s) (ns:s≠T.root)
    (C:Nat) : ((G.kids s).map fun y=>(fixedWindow G A s C y).charge).sum≤22*T.vertices.length+4*T.vertices.length*C := by
  have p:=branch_volume (G.child_list vs)
  have sh:visitsAt T s (G.kids s)≤T.vertices.length := by
    unfold visitsAt
    rw [p.2]
    exact distinct_length (G.child_list vs).one_fork (w:=T.vertices) (by
      intro x m
      obtain ⟨_,_,h⟩:=List.mem_flatMap.mp m
      exact (List.mem_filter.mp h).1)
  have a:=map_sum_mono (G.kids s) _ (fun y=>8*T.vertices.countP (limb T s y)+4*C+14)
    (fun y ym=>arm_window_bill C _ (fixed_window_ok G A vs ns C y ym))
  rw [map_sum_add,map_sum_add,map_sum_mul,sum_const,sum_const] at a
  change ((G.kids s).map _).sum≤8*visitsAt T s (G.kids s)+4*C*(G.kids s).length+14*(G.kids s).length at a
  have q:=Nat.mul_le_mul_left (4*C) (by unfold visitsAt at sh; omega : (G.kids s).length≤T.vertices.length)
  have e:4*T.vertices.length*C=4*C*T.vertices.length:=by ac_rfl
  have len:(G.kids s).length≤T.vertices.length:=by unfold visitsAt at sh; omega
  rw [e]
  omega

-- Root all-pool, no skipped child, sole selected white-count exact.
theorem root_all_work (white black:List (Nat×Nat)) (C:Nat) :
    let p:Pool:=⟨white.length,black.length,white.length,white.length,C+2⟩
    buildWork (fun _=>true) white (Hlo p) (Hhi p)+
      buildWork (fun _=>true) black (Wlo p) (Whi p)+
      buildWork (fun _=>true) black 0 (Tophi p)≤4*C+14 := by
  intro p
  have h:=three_window_work p (by simp [p,StaticPoolBounds.Valid]) (fun _=>true) white black
    (by simp [p]) (by simp [p])
  have zero (a:List (Nat×Nat)) : (a.filter (fun _=>false)).length=0 := by induction a <;> simp_all
  simp [p,StaticPoolBounds.rejected,zero] at h
  dsimp [p]
  change _≤4*C+14
  omega

#print axioms fixed_windows_bound
#print axioms root_all_work
#print axioms site_valid
#print axioms make_window_ok
#print axioms seed_windows_bound
#print axioms tag_filter
#print axioms column_perm
#print axioms column_reject
#print axioms exclude_mass
#print axioms actual_window_range
end AFParameterArms

