import CalendarPrice
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

variable {es : List Receipt} {e : Receipt}

theorem Replay.member (g : Replay T s A t rs es n) (m : e∈es) :
    ∃ u, Legal e.layer u e.pick ∧ Drawn T s A u e := by
  induction g with
  | nil => contradiction
  | cons leg dr _ ih =>
    rcases List.mem_cons.mp m with rfl|h
    · exact ⟨_,leg,dr⟩
    · exact ih h
#print axioms Replay.member

theorem Replay.parking (g : Replay T s A t (rows T s A) es n) (vs : T.valid s)
    (m : e∈es) (st : e.pick.stop=1) :
    BranchAt T s e.layer.idx := by
  obtain ⟨u,leg,_⟩ := g.member m
  have mem : e.layer∈rows T s A := g.layers ▸ (List.mem_map.mpr ⟨e,m,rfl⟩ : e.layer∈es.map Receipt.layer)
  obtain ⟨i,lo,_,eq⟩ := row_mem.mp mem
  have cap := leg.parking
  rw [st,← eq] at cap
  rw [← eq]
  apply (row_stop (A:=A) vs lo).mp
  apply Nat.le_antisymm _ cap
  simp only [row]
  split <;> decide
#print axioms Replay.parking

theorem Replay.direct_at (g : Replay T s A t (rows T s A) es n) (vs : T.valid s)
    (va : ValidHoles T.cutTree A) (m : e∈es) (st : e.pick.stop=1) (ms : 0<e.pick.m) :
    ∃ x∈e.supply, ∃ z, Parking T.cutTree (ascent T s) (T.dep s) e.layer.idx z ∧
      level T s x=e.layer.idx ∧ level T s z=e.layer.idx ∧
      radial T s z=1 ∧ T.cutTree.distance x z+2=radial T s x+radial T s z := by
  obtain ⟨_,_,draw⟩ := g.member m
  obtain ⟨x,mx,hx⟩ := draw.side ms
  obtain ⟨_,ok⟩ := g.parking vs m st
  obtain ⟨z,p,eq,r,d⟩ := park_direct vs va ok.positive ok.interior hx
  have ix := draw.whereAt _ (List.mem_append_left _ mx)
  exact ⟨x,mx,z,p,ix,eq.trans ix,r,d⟩
#print axioms Replay.direct_at

end Scan
end P2775Temporal
