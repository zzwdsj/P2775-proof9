import AFParamFinalSound
namespace AFParamInputCap
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged

-- Literal source cap: road scan never counts s; input hole scan explicitly
-- omits robot s; leaf test uses input degree before rooting.
def roadBlack (T:RootedTree) (s:Nat) (A:Holes):Nat:=
  ((List.range' 1 (T.dep s)).filter fun i=>!(A (ascent T s i))).length
def trueHoles (T:RootedTree) (s:Nat) (A:Holes):Nat:=
  (T.vertices.filter fun i=>i != s && A i).length
def capLiteral {T:RootedTree} (G:Scan.Adj T) (W:World):Nat:=
  min T.vertices.length (min
    (2*roadBlack T W.robot W.holes+(if (G.g W.robot).length≤1 then 0 else 4))
    (trueHoles T W.robot W.holes+(if (G.g W.robot).length≤1 then 1 else 3)))

theorem black_list (rs:List Layer):
    BlackCapBridge.black rs=((rs.filter fun r=>!r.realHole).length:Int):=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    cases e:r.realHole <;> simp [BlackCapBridge.black,e,ih] <;> omega

theorem black_exact {T:RootedTree} (W:World):OptimalBlackCap.blackTotal T W=roadBlack T W.robot W.holes:=by
  unfold OptimalBlackCap.blackTotal roadBlack
  rw [black_list]
  simp [Scan.rows,List.filter_map,Function.comp_def,Scan.row]

theorem exclude_one (xs:List Nat) (s:Nat) (A:Nat→Bool)
    (nd:xs.Nodup) (mem:s∈xs) (ha:A s=true):
    (xs.filter A).length=(xs.filter fun i=>i != s&&A i).length+1:=by
  induction xs with
  | nil=>simp at mem
  | cons x xs ih=>
    obtain ⟨fresh,nds⟩:=List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl|sm
    · have eq:(xs.filter fun i=>i != s&&A i)=xs.filter A:=by
        apply List.filter_congr
        intro i im
        have ne:i≠s:=by intro h;subst i;contradiction
        simp [ne]
      simp [ha,eq]
    · have ne:x≠s:=by intro h;subst x;contradiction
      cases hx:A x <;> simp [hx,ne,ih nds sm] <;> omega

theorem holes_exact {T:RootedTree} {W:World} (vs:T.valid W.robot) (ha:W.holes W.robot=true):
    AFHoleGeometry.H T W.holes=trueHoles T W.robot W.holes:=by
  unfold AFHoleGeometry.H trueHoles
  have h:=exclude_one T.vertices W.robot W.holes T.nd vs ha
  omega

theorem degree_kids {T:RootedTree} (G:Scan.Adj T) {s:Nat} (vs:T.valid s) (ns:s≠T.root):
    (G.g s).length≤1↔G.kids s=[]:=by
  have parent:T.par s∈G.g s:=(G.edges s vs _).mpr ⟨vs,T.parent_mem s vs ns,.inl ⟨ns,rfl⟩⟩
  have cnt:=exclude_one (G.g s) (T.par s) (fun _=>true) (G.nd s vs) parent rfl
  have eq:((G.g s).filter (fun _=>true))=G.g s:=by induction (G.g s) <;> simp_all
  rw [eq] at cnt
  have e:(G.g s).length=(G.kids s).length+1:=by simpa [Scan.Adj.kids] using cnt
  rw [←List.length_eq_zero_iff]
  omega

theorem cap_exact {T:RootedTree} (G:Scan.Adj T) {W:World}
    (vs:T.valid W.robot) (ns:W.robot≠T.root) (ha:W.holes W.robot=true):
    capLiteral G W=OptimalCappedBudget.cap G W:=by
  unfold capLiteral OptimalCappedBudget.cap OptimalBlackCap.M OptimalCappedBudget.leafFlag
  rw [black_exact W,holes_exact vs ha]
  by_cases hk:G.kids W.robot=[]
  · have h: (G.g W.robot).length≤1:=(degree_kids G vs ns).mpr hk
    simp [hk,h]
  · have h:¬(G.g W.robot).length≤1:=fun d=>hk ((degree_kids G vs ns).mp d)
    simp [hk,h]

theorem cap_nonneg_le {T:RootedTree} (G:Scan.Adj T) (W:World):
    capLiteral G W≤T.vertices.length:=Nat.min_le_left _ _

theorem cap_bound {T:RootedTree} (G:Scan.Adj T) (W:World):
    capLiteral G W≤2*(min (roadBlack T W.robot W.holes) (trueHoles T W.robot W.holes))+4:=by
  unfold capLiteral
  have a: min T.vertices.length (min (2*roadBlack T W.robot W.holes+(if (G.g W.robot).length≤1 then 0 else 4))
      (trueHoles T W.robot W.holes+(if (G.g W.robot).length≤1 then 1 else 3)))≤
      2*roadBlack T W.robot W.holes+(if (G.g W.robot).length≤1 then 0 else 4):=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have b: min T.vertices.length (min (2*roadBlack T W.robot W.holes+(if (G.g W.robot).length≤1 then 0 else 4))
      (trueHoles T W.robot W.holes+(if (G.g W.robot).length≤1 then 1 else 3)))≤
      trueHoles T W.robot W.holes+(if (G.g W.robot).length≤1 then 1 else 3):=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  by_cases x:(G.g W.robot).length≤1 <;> simp [x] at a b ⊢ <;> omega

theorem root_road_black {T:RootedTree} (A:Holes):roadBlack T T.root A=0:=by
  simp [roadBlack,T.root_depth]

#print axioms black_exact
#print axioms holes_exact
#print axioms degree_kids
#print axioms cap_exact
#print axioms cap_bound
end AFParamInputCap

