import ParkFee
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}
variable (d : RearSpan T y s h A)
    (parks : ValidParks T.cutTree (ascent T y) (T.dep y) 0 P)

def SideAt (T : RootedTree) (y i x : Nat) :=
  ∃ z, Parking T.cutTree (ascent T y) (T.dep y) i z ∧ Inside T (ascent T y i) z x

theorem side_at_level (vy : T.valid y) (pos : 0<i) (lt : i<T.dep y)
    (eq : level T y x=i) (ne : x≠ascent T y i) : SideAt T y i x := by
  have sp := ascent_spine vy
  obtain ⟨v,dep⟩ := ascent_level vy (Nat.le_of_lt lt)
  have nr : ascent T y i≠T.root := by intro e; rw [e,T.root_depth] at dep; omega
  obtain ⟨z,e,m⟩ := branch_neighbour_exists T v nr ne
  refine ⟨z,⟨pos,lt,e,?_,?_⟩,m⟩
  · intro b
    subst z
    have edge : T.cutTree.edge (ascent T y (i-1)) (ascent T y i) := CutTree.edge_symm e
    exact (opposite_branch edge.2.2 x).mpr
      ((projection_branch sp pos (by omega) x).mp (Nat.le_of_eq eq.symm)) m
  · intro b
    subst z
    have bad : i+1≤level T y x := (projection_branch sp (j:=i+1) (by omega) lt x).mpr m
    omega

theorem SideAt.level_eq (vy : T.valid y) (side : SideAt T y i x) : level T y x=i := by
  obtain ⟨z,p,m⟩ := side
  exact parking_branch_projection (ascent_spine vy) p m

theorem Routing.center_use (g : Routing T y P A L) (c : Centered T y h P L)
    (lo : 0<i) (hi : i≤h) (m : ((false,ascent T y i),v)∈L) :
    v=ascent T y i ∨ (i=2 ∧ (1,v)∈P ∧ Loan P L (ascent T y i)) := by
  rcases c i lo hi with own|⟨two,q,z,mq,mz,p⟩
  · exact .inl (congrArg Prod.snd (same_key g.sources m own rfl))
  · have e : v=z := congrArg Prod.snd (same_key g.sources m mz rfl)
    exact .inr ⟨two,e.symm ▸ p,q,z,mq,mz,p⟩

include d parks in
theorem RearSpan.parking_source (va : ValidHoles T.cutTree A) (ns : s≠T.root)
    (g : Routing T y P A L) (c : Centered T y h P L)
    (mp : (r,z)∈P) (hi : r≤h) (m : (b,z)∈L) :
    (r=1 ∨ r=h) ∧
    ((b.1=true ∧ level T y b.2=0 ∧ 1∈layers P ∧ 1<r ∧ r=h) ∨
    (b.1=false ∧ A b.2=true ∧
      (h<level T y b.2 ∨ SideAt T y 1 b.2 ∨ (1<h ∧ SideAt T y h b.2) ∨
        (r=1 ∧ 2≤h ∧ b.2=ascent T y 2 ∧ Loan P L b.2)))) := by
  have pk : Parking T.cutTree (ascent T y) (T.dep y) r z := (parks.1 _ mp).2
  have rz : level T y z=r := parking_projection (ascent_spine d.start) pk
  have rr : r=1 ∨ r=h := by
    by_cases e : r=h
    · exact .inr e
    exact .inl (d.layers_only parks (List.mem_map.mpr ⟨_,mp,rfl⟩) (by omega))
  refine ⟨rr,?_⟩
  obtain ⟨f,x⟩ := b
  cases f with
  | true =>
    obtain ⟨_,zero,stop,lt⟩ := d.rear_release parks (x:=x) (v:=z) (g.send _ m) (by omega)
    exact .inl ⟨rfl,zero,stop,by omega,by omega⟩
  | false =>
    have ini : A x=true ∧ 0<level T y x := g.send _ m
    refine .inr ⟨rfl,ini.1,?_⟩
    dsimp only
    by_cases front : h<level T y x
    · exact .inl front
    have bound : h<T.dep y := by
      have := d.limit
      exact Nat.lt_of_le_of_ne this (fun e => ns (d.top.symm.trans (e ▸ ascent_root d.start)))
    by_cases center : x=ascent T y (level T y x)
    · have use := g.center_use c ini.2 (by omega) (v:=z) (by rw [← center]; exact m)
      rcases use with bad|⟨two,p,loan⟩
      · exact False.elim (park_off_spine (ascent_spine d.start) pk (by omega) bad)
      have one : level T y z=1 := parking_projection (ascent_spine d.start) (parks.1 _ p).2
      exact .inr (.inr (.inr ⟨by omega,by omega,by rwa [two] at center,by rwa [← center] at loan⟩))
    have side := side_at_level d.start ini.2 (by omega) rfl center
    by_cases e : level T y x=1
    · exact .inr (.inl (e ▸ side))
    obtain ⟨a,p,_⟩ := show SideAt T y (level T y x) x from side
    have eq : level T y x=h := by
      by_cases b : level T y x=h
      · exact b
      exact False.elim (d.narrow _ _ p (by omega) (by omega))
    exact .inr (.inr (.inl ⟨by omega,eq ▸ side⟩))

-- CHECKPOINT parking_source 排尽后方停车的四类来源，Y 直付 s 必须先在 u 停车，中心借用仅 c₁。
#print axioms RearSpan.parking_source
end P2775Temporal
