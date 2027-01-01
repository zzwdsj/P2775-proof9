import RearSources
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}
variable (d : RearSpan T y s h A)
    (parks : ValidParks T.cutTree (ascent T y) (T.dep y) 0 P)

theorem SideAt.other_price (vy : T.valid y) (side : SideAt T y i x)
    (p : Parking T.cutTree (ascent T y) (T.dep y) r z) (ne : i≠r) :
    T.cutTree.distance x z =
    T.cutTree.distance (ascent T y i) x + (i-r+(r-i)) + 1 := by
  obtain ⟨a,q,m⟩ := side
  have sp := ascent_spine vy
  have left : ¬Inside T (ascent T y i) a z := by
    intro h
    exact ne ((parking_branch_projection sp q h).symm.trans (parking_projection sp p))
  have right : ¬Inside T (ascent T y r) z (ascent T y i) := by
    intro h
    exact ne ((spine_project sp (Nat.le_of_lt q.interior)).symm.trans (parking_branch_projection sp p h))
  have eq := branch_distance T.cutTree.compatible q.edge.2.2 m left
  have eq2 := branch_distance T.cutTree.compatible p.edge.2.2 (branch_self p.edge.2.2) right
  have lt := p.interior
  have hi := q.interior
  unfold CutTree.distance
  rw [eq,dist_symm _ (ascent T y i) z,eq2,p.edge.2.2]
  rcases Nat.lt_or_gt_of_ne ne with a|a
  · rw [dist_symm _ (ascent T y r) (ascent T y i),sp.geodesic i r (by omega) (by omega)]
    omega
  · rw [sp.geodesic r i (by omega) (by omega)]
    omega

theorem y_park_price (vy : T.valid y) (zero : level T y x=0)
    (p : Parking T.cutTree (ascent T y) (T.dep y) r z) :
    T.cutTree.distance x z=T.cutTree.distance (ascent T y 1) x + (r-1)+1 := by
  have sp := ascent_spine vy
  have lo := p.positive
  have hi := p.interior
  have edge := spine_edge sp (i:=0) (by omega)
  have out : ¬Inside T y (ascent T y 1) x := fun m =>
    Nat.ne_of_gt (show 0<level T y x from (projection_branch sp (j:=1) (by omega) (by omega) x).mpr m) zero
  have e := branch_distance T.cutTree.compatible edge.2.2 (branch_self edge.2.2) out
  rw [edge.2.2] at e
  have rz : level T y z=r := parking_projection sp p
  have ns : y≠T.root := by intro b; rw [b,T.root_depth] at hi; omega
  have bill := crossing_distance vy ns zero (y:=z) (by omega)
  have outside : ¬Inside T (ascent T y r) z (ascent T y 1) := by
    intro h
    have one := (spine_project sp (i:=1) (by omega)).symm.trans (parking_branch_projection sp p h)
    rw [← one] at h
    exact center_not_branch _ _ _ h
  have t := branch_distance T.cutTree.compatible p.edge.2.2 (branch_self p.edge.2.2) outside
  rw [p.edge.2.2,dist_symm _ (ascent T y r) (ascent T y 1),sp.geodesic 1 r lo (by omega),
    dist_symm _ z (ascent T y 1)] at t
  change T.cutTree.distance (ascent T y 1) x=1+T.cutTree.distance y x at e
  change T.cutTree.distance (T.par y) z=1+(r-1) at t
  omega

include d parks in
theorem RearSpan.local_payment (a : Routing T y P A L) (c : Centered T y h P L)
    (m : (r,z)∈P) (pay : ((false,x),z)∈L) (side : SideAt T y r x) :
    ∃ Q j M, NewPark T y P Q r z j ∧ Routing T y Q A M ∧ Centered T y h Q M ∧
      ((false,x),j)∈M ∧ T.cutTree.distance x j + 1=T.cutTree.distance (ascent T y r) x ∧
      travel T M + T.cutTree.distance x z = travel T L + T.cutTree.distance x j ∧
      travel T M ≤ travel T L := by
  obtain ⟨j,p,ins⟩ := side
  obtain ⟨Q,g⟩ := new_park d.start parks m p
  have eq : T.cutTree.distance x j + 1=T.cutTree.distance (ascent T y r) x := by
    unfold CutTree.distance
    rw [dist_symm _ x j]
    exact ins.symm
  have bound : T.cutTree.distance (ascent T y r) x ≤ 1+T.cutTree.distance x z := by
    have tri := dist_triangle T.cutTree.cuts (ascent T y r) z x
    rw [(parks.1 _ m).2.edge.2.2,dist_symm _ z x] at tri
    exact tri
  have fee : travel T (L.map (moveWire z j)) + T.cutTree.distance x z =
      travel T L + T.cutTree.distance x j := g.travel_eq a pay
  exact ⟨Q,j,_,g,g.routing a,g.centered c d.limit,
    List.mem_map.mpr ⟨_,pay,by simp [moveWire,moveSupply,trade]⟩,eq,fee,by omega⟩

-- CHECKPOINT local_payment 在实际 Routing 达到本地 λ−1 并保留中心规范。other_price 与 y_park_price 计算异组及 Y 直付。
#print axioms SideAt.other_price
#print axioms y_park_price
#print axioms RearSpan.local_payment
end P2775Temporal
