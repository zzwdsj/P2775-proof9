import PlanStep
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}
variable {es : List Receipt} {e : Receipt} {P : List Pulse} {q : Pulse} {Y : List Nat}
variable {M R : PairList Nat} {u k X U V : List Nat} {F : List Wire} {b : List Supply} {c : Nat}

-- Keep the old matrix on the right of the inequality. The new prefix
-- choices need only agree with the old cardinalities at each level.
theorem matrix_layout (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A)
    (neg : t.b≤0) (debt : Debt T s A t.need E d j) (good : Good T s Q)
    (g : FrontPlan T s Q E F u k b) (sel : Selected T s Q E F b)
    (ha : u.length=t.a) (hl : k.length=t.l) (hc : b.length=t.b.natAbs)
    (mat : Matrix T s Q E u k b.length M R Y)
    (source : ∀ x, x∈src M ↔ (false,x)∈b++F.map Prod.fst) :
    ∃ L : Layout T s A, L.entry=t ∧ L.d=d ∧ L.Q=Q ∧ L.X=src M ∧ L.Y=Y ∧
      estimate T s L.X (List.replicate L.entry.b.natAbs (T.par s)++L.Y)+
      releaseBill T s L.P L.entry.a L.entry.l ≤ matrixPrice T s u k M R+cost (rebate T s) M := by
  let P := timeline T s Q (src R) (u++(k++dst R))
  have cal : Calendar T s Q P := time_calendar good _ _
  obtain ⟨rel,uses⟩ := mat.timeline vs good
  obtain ⟨sch,cnt⟩ := mat.schedule cal rel uses
  have price := mat.scheduled_lower vs ns cal rel uses
  rw [ha,hl] at cnt price
  rw [hc] at price
  have len := mat.targets.length_eq
  simp only [dst,List.length_map,List.length_append,List.length_replicate,hc] at len
  have total : (src M).length=t.b.natAbs+Y.length := by rw [src,List.length_map,len]
  have ix : P.map Pulse.idx=List.range' 1 (T.dep s) := by
    simp [P,timeline,Function.comp_def,pulseAt]
  have stops : ∀ q∈P, q.stop=stopAt Q q.idx := by
    intro q m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl
  exact ⟨⟨t,Q,F,b,u,k,E,src M,Y,P,j,d,vs,ns,va,neg,debt,g,sel,mat.initND,source,total,
    sch,cnt,ix,stops⟩,rfl,rfl,rfl,rfl,rfl,price⟩
#print axioms matrix_layout

theorem plan_run (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A)
    (neg : t.b≤0) (debit : RealDebit T s A t.need E d) (good : Good T s Q)
    (g : FrontPlan T s Q E F u k b) (sel : Selected T s Q E F b)
    (ha : u.length=t.a) (hl : k.length=t.l) (hc : b.length=t.b.natAbs) :
    ∃ n, Run t (rows T s A) n := by
  obtain ⟨j,debt⟩ := debt_exists debit
  obtain ⟨M,R,Y,mat,source,_⟩ := plan_matrix g
  obtain ⟨L,rfl,_⟩ := matrix_layout vs ns va neg debt good g sel ha hl hc mat source
  obtain ⟨_,_,r,_⟩ := L.replay
  exact ⟨_,r.run⟩
#print axioms plan_run

end Scan
end P2775Temporal
