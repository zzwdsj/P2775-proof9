import RearRelease
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}
variable (d : RearSpan T y s h A)
    (parks : ValidParks T.cutTree (ascent T y) (T.dep y) 0 P)

theorem pull_three {α : Type} {l : List α} {a b c : α}
    (ma : a∈l) (mb : b∈l) (mc : c∈l) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ∃ r, l.Perm (a::b::c::r) := by
  obtain ⟨r,p⟩ := pull_front ma
  obtain ⟨t,q⟩ := pull_front ((List.mem_cons.mp (p.mem_iff.mp mb)).resolve_left ab.symm)
  obtain ⟨u,w⟩ := pull_front ((List.mem_cons.mp (q.mem_iff.mp
    ((List.mem_cons.mp (p.mem_iff.mp mc)).resolve_left ac.symm))).resolve_left bc.symm)
  exact ⟨u,p.trans (.cons _ (q.trans (.cons _ w)))⟩

include d parks in
theorem RearSpan.loan_price (p : (1,z)∈P) (lo : 1<i) (hi : i≤h)
    (zero : level T y x=0) :
    T.cutTree.distance x (ascent T y i) + T.cutTree.distance (ascent T y i) z =
      T.cutTree.distance (ascent T y 1) x + 2*(i-1)+1 := by
  have sp := ascent_spine d.start
  have le := Nat.le_trans hi d.limit
  have eq : level T y (ascent T y i)=i := spine_project sp le
  have ne : y≠T.root := by intro e; rw [e,T.root_depth] at le; omega
  have cross := crossing_distance (y:=ascent T y i) d.start ne zero (by omega)
  have park : Parking T.cutTree (ascent T y) (T.dep y) 1 z := (parks.1 _ p).2
  have later := park.release_distance (T:=T) sp (v:=ascent T y i) (show 1<level T y _ by omega)
  have dist1 : T.cutTree.distance (ascent T y 1) (ascent T y i)=i-1 := sp.geodesic 1 i (by omega) le
  have sx : T.cutTree.distance (ascent T y 1) x=T.cutTree.distance y x+1 := by
    have edge := spine_edge sp (i:=0) (by omega)
    have out : ¬Inside T y (ascent T y 1) x :=
      fun b => Nat.ne_of_gt ((front_level d.start ne).mpr b) zero
    have e := branch_distance T.cutTree.compatible edge.2.2 (branch_self edge.2.2) out
    rw [edge.2.2,Nat.add_comm 1] at e
    exact e
  have sym : T.cutTree.distance (ascent T y i) z=T.cutTree.distance z (ascent T y i) :=
    dist_symm _ _ _
  change T.cutTree.distance x (ascent T y i)=T.cutTree.distance y x+1+
    T.cutTree.distance (ascent T y 1) (ascent T y i) at cross
  omega

theorem Routing.rotate (g : Routing T y P A L) {q c : Nat}
    (mq : ((true,q),x)∈L) (mz : ((false,x),z)∈L) (mc : Own c∈L)
    (ne : x≠c) (xs : CanSend T y P A (false,x) x) (qc : CanSend T y P A (true,q) c)
    (le : T.cutTree.distance q c + T.cutTree.distance c z ≤
      T.cutTree.distance q x + T.cutTree.distance x z) :
    ∃ M, Routing T y P A M ∧ travel T M ≤ travel T L ∧
      Own x∈M ∧ ((true,q),c)∈M ∧ ((false,c),z)∈M ∧
      ∀ v, v≠c → Own v∈L → Own v∈M := by
  obtain ⟨R,hp⟩ := pull_three mq mz mc (by simp) (by simp [Own]) (by simp [Own,ne])
  have a := g.perm hp
  let M := ((true,q),c)::((false,c),z)::Own x::R
  have hs : (L.map Prod.fst).Perm (M.map Prod.fst) :=
    (hp.map Prod.fst).trans (.cons _ (.swap _ _ _))
  have ht : (M.map Prod.snd).Perm (L.map Prod.snd) := by
    apply List.Perm.trans _ (hp.map Prod.snd).symm
    exact (List.Perm.swap _ _ _).trans ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
  refine ⟨M,g.rewire (hs.nodup_iff.mp g.sources) ht ?_,?_,.tail _ (.tail _ (.head _)),
    .head _,.tail _ (.head _),?_⟩
  · intro e he
    simp only [M,List.mem_cons] at he
    rcases he with rfl|rfl|rfl|he
    · exact qc
    · exact g.send (Own c) mc
    · exact xs
    · exact a.send e (.tail _ (.tail _ (.tail _ he)))
  · rw [travel_perm T hp]
    have diag : ∀ t, T.cutTree.distance t t=0 := fun _ => dist_diag _ _
    simp only [M,Own,travel,List.map_cons,List.sum_cons,spanFee,diag]
    omega
  · intro v nv mv
    have m := hp.mem_iff.mp mv
    simp only [List.mem_cons] at m
    rcases m with e|e|e|m
    · simp [Own] at e
    · have eq : v=x := congrArg (fun e : Wire => e.1.2) e
      subst v
      exact .tail _ (.tail _ (.head _))
    · exact False.elim (nv (congrArg Prod.snd e))
    · exact .tail _ (.tail _ (.tail _ m))

-- CHECKPOINT loan_price 精确两弧费，rotate 三弧轮换保源、目标、其他自供与时序。
#print axioms RearSpan.loan_price
#print axioms Routing.rotate
end P2775Temporal
