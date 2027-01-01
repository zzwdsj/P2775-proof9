import AFComplete
namespace TeachingMetric
open P2775Temporal P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

-- If the old source belongs to a strictly earlier layer and the target
-- to a later layer, its actual tree-geodesic passes through the center.
theorem across_center {T:CutTree} {path:Nat→Nat} {n r x w:Nat}
    (sp:Spine T path n) (rp:0<r) (rn:r≤n)
    (xl:project T.cuts (path 0) (path n) x<r)
    (wr:r≤project T.cuts (path 0) (path n) w):
    1≤T.distance x (path r) ∧
    T.distance x w=T.distance x (path r)+T.distance (path r) w := by
  have edge:=spine_edge sp (i:=r-1) (by omega : r-1+1≤n)
  rw [show r-1+1=r by omega] at edge
  have xb:¬Branch T.cuts (path (r-1)) (path r) x:=fun h=>Nat.not_le_of_lt xl ((projection_branch sp rp rn x).mpr h)
  have wb:Branch T.cuts (path (r-1)) (path r) w:=(projection_branch sp rp rn w).mp wr
  have e:=unit_difference edge.2.2 x
  have e':=unit_difference edge.2.2 w
  have rx:Branch T.cuts (path r) (path (r-1)) x:= by
    unfold Branch at xb ⊢
    omega
  have rw':¬Branch T.cuts (path r) (path (r-1)) w:=by
    unfold Branch at wb ⊢;omega
  have h:=branch_distance T.compatible (CutTree.edge_symm edge).2.2 rx rw'
  unfold Branch at rx
  change 1≤dist T.cuts x (path r) ∧ dist T.cuts x w=dist T.cuts x (path r)+dist T.cuts (path r) w
  rw [dist_symm T.cuts x (path r)]
  omega

theorem across_center_root {T:RootedTree} {y r x w:Nat} (vy:T.valid y)
    (rp:0<r) (rn:r≤T.dep y) (xl:level T y x<r) (wr:r≤level T y w):
    1≤T.cutTree.distance x (ascent T y r) ∧
    T.cutTree.distance x w=T.cutTree.distance x (ascent T y r)+T.cutTree.distance (ascent T y r) w:=by
  have h:=across_center (ascent_spine vy) rp rn (x:=x) (w:=w)
  simpa [level,ascent] using h xl wr

theorem side_release_root {T:RootedTree} {y r z w:Nat} (vy:T.valid y)
    (park:Parking T.cutTree (ascent T y) (T.dep y) r z)
    (later:r<level T y w):
    T.cutTree.distance z w=1+T.cutTree.distance (ascent T y r) w := by
  exact Parking.release_distance (ascent_spine vy) park (by simpa [level,ascent] using later)

theorem pay_later_cost {T:CutTree} {a z u:Nat} :
    T.distance a u≤T.distance a z+T.distance z u:=
  dist_triangle T.cuts a z u

-- The unique old release is at positive distance behind the center;
-- redirecting the parking payer to its target does not increase distance.
theorem one_old_cost {T:RootedTree} {y r z x a w:Nat} (vy:T.valid y)
    (park:Parking T.cutTree (ascent T y) (T.dep y) r z)
    (earlier:level T y x<r) (later:r<level T y w):
    T.cutTree.distance a w≤T.cutTree.distance a z+T.cutTree.distance x w:=by
  let c:=ascent T y r
  have t1:=dist_triangle T.cutTree.cuts a z c
  have t2:=dist_triangle T.cutTree.cuts a c w
  have edge:=park.edge.2.2
  rw [dist_symm _ z c] at t1
  have cross:=across_center_root vy park.positive (Nat.le_of_lt park.interior) earlier (Nat.le_of_lt later)
  change T.cutTree.distance a w≤T.cutTree.distance a z+T.cutTree.distance x w
  change 1≤T.cutTree.distance x c ∧ T.cutTree.distance x w=T.cutTree.distance x c+T.cutTree.distance c w at cross
  change dist T.cutTree.cuts c z=1 at edge
  unfold CutTree.distance at *
  omega

theorem two_targets_cost {T:RootedTree} {y r z x a w u:Nat} (vy:T.valid y)
    (park:Parking T.cutTree (ascent T y) (T.dep y) r z)
    (earlier:level T y x<r) (later:r<level T y w) (lateU:r<level T y u):
    T.cutTree.distance a w+T.cutTree.distance x u≤
      T.cutTree.distance a z+T.cutTree.distance x w+T.cutTree.distance z u:=by
  let c:=ascent T y r
  have t1:=dist_triangle T.cutTree.cuts a z c
  have t2:=dist_triangle T.cutTree.cuts a c w
  have t3:=dist_triangle T.cutTree.cuts x c u
  have edge:=park.edge.2.2
  rw [dist_symm _ z c] at t1
  have cross:=across_center_root vy park.positive (Nat.le_of_lt park.interior) earlier (Nat.le_of_lt later)
  have su:=side_release_root vy park lateU
  change 1≤T.cutTree.distance x c ∧ T.cutTree.distance x w=T.cutTree.distance x c+T.cutTree.distance c w at cross
  change dist T.cutTree.cuts c z=1 at edge
  change T.cutTree.distance z u=1+T.cutTree.distance c u at su
  unfold CutTree.distance at *
  omega

-- Strictly nearer replacement of an old selected release by an unselected
-- centre in a real corridor. This is an actual tree metric theorem.
theorem newer_strict_cost {T:RootedTree} {y a b i x w:Nat} (vy:T.valid y)
    (apos:0<a) (ai:a≤i) (ib:i<b) (bn:b≤T.dep y)
    (old:level T y x<a) (future:b≤level T y w) :
    T.cutTree.distance (ascent T y i) w+1≤T.cutTree.distance x w:=by
  have sc:=across_center_root vy apos (by omega : a≤T.dep y) old (by omega : a≤level T y w)
  have sp:=ascent_spine vy
  have edge:=sp.geodesic a i ai (by omega)
  have levelI:level T y (ascent T y i)=i:=by
    simpa [level,ascent] using (spine_project sp (i:=i) (by omega))
  by_cases same:a=i
  · subst i; omega
  · have h:=across_center_root vy (by omega : 0<i) (by omega : i≤T.dep y) (x:=ascent T y a)
      (w:=w) (by
        have t:=spine_project sp (i:=a) (by omega)
        have t':level T y (ascent T y a)=a:=by simpa [level,ascent] using t
        omega) (by omega)
    omega

#print axioms across_center
#print axioms across_center_root
#print axioms side_release_root
#print axioms pay_later_cost
#print axioms one_old_cost
#print axioms two_targets_cost
#print axioms newer_strict_cost
end TeachingMetric
