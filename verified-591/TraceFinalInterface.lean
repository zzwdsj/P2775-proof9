import TraceFinalProgram
import FinalBillSignature
namespace P2775Temporal.Scan.TraceFinal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

variable {T : RootedTree} {W : World} {a : ForwardTables}

theorem stage_kept (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    firstOnly (j.adj.seenKey W.holes) [] (seeds (stages j.adj W.robot W.holes a))=
      j.adj.kept W.holes W.robot := by
  have eq : canProbe T W.robot W.holes a=probeGuard T W.robot W.holes := by
    funext z
    cases z <;> simp [canProbe,probeGuard,u.counts]
  rw [stages_val,eq,j.adj.cpp_deep j.vs j.ns]
  rfl
#print axioms stage_kept

-- Arithmetic on rejected m has no ticket hypothesis.
theorem m_input (j : Job T W) {z : Seed} (h : z∈j.adj.seeds W.robot) :
    let f := forkFor j.adj W.robot W.holes z
    f.b=seedVectors j z ∧ f.b.sizeY≤T.vertices.length ∧ f.b.sizeG≤T.vertices.length ∧
    (∃ R, f.blocked=blockedCount T W.holes R) ∧
    ∀ m∈List.range' 1 f.b.sizeY, fits32 (f.remain m) ∧ fits32 ((m:Int)-f.b.y0) := by
  intro f
  have e : f.b=seedVectors j z := by cases z <;> rfl
  obtain ⟨y,g,_⟩ := vector_cap j h
  have b : ∃ R, f.blocked=blockedCount T W.holes R := by
    have zero : blockedCount T W.holes (fun _ => false)=0 := by
      unfold blockedCount volume
      induction T.vertices <;> simp_all only [List.countP_nil,List.countP_cons,Bool.and_false,
        Bool.false_and,if_false,Bool.false_eq_true,Nat.add_zero]
    cases (j.adj.cover j.vs j.ns z).mp h with
    | child | probe => exact ⟨_,zero.symm⟩
    | @deep l u y a r d _ _ w _ =>
      have vv := P2775Tree.Walk.valid_vertices w j.vs
      have sub : ∀ x∈W.robot::(l++[u]), T.valid x := by
        intro x mx
        apply vv
        simp at mx ⊢
        exact mx.imp_right (fun g => g.imp_right (fun k => Or.inl k))
      exact ⟨chainRegion l u,(chain_values W.holes d sub).1⟩
  refine ⟨e,e.symm ▸ y,e.symm ▸ g,b,?_⟩
  obtain ⟨R,r⟩ := b
  intro m mem
  rw [e] at mem
  have p := (before_m j h R).2 m mem
  rw [Fork.remain,e,r]
  exact ⟨p.2.2.2.1,p.2.2.2.2.1⟩
#print axioms m_input

def actualBins (j : Job T W) (x : Ticket) :=
  let t := x.2
  let b := j.adj.vectors W.holes (ascent T t.y 1) t.y
  let v := (both b t.m t.g x.1).2
  Bins.mk v.2.1 (j.adj.otherDepths W.holes W.robot t.y (t.h-1)) v.2.2

theorem ticket_values (j : Job T W) {x : Ticket} (mem : x∈tickets j) :
    let t := x.2
    let b := j.adj.vectors W.holes (ascent T t.y 1) t.y
    (both b t.m t.g x.1).2.1=t.base ∧
    actualBins j x=forkDepths T W.holes t.y W.robot t.h t.m t.g ∧
    0<t.h ∧ t.h≤999 ∧ x.1≤t.base ∧ t.base≤3003000 := by
  intro t b
  have base := ticket_base j mem
  refine ⟨?_,?_,base⟩
  · obtain ⟨z,h,k⟩ := List.mem_flatMap.mp mem
    have hz := (first_only (j.adj.seenKey W.holes) []
      ((j.adj.seeds W.robot).filter (probeGuard T W.robot W.holes))).1 h
    have e := site_eq j.adj j.vs j.ns W.holes (List.mem_filter.mp hz).1
    rw [← counted] at k
    obtain ⟨m,_,g⟩ := List.mem_flatMap.mp k
    dsimp only at g
    split at g
    · have yz : (forkFor j.adj W.robot W.holes z).y=tip z := by cases z <;> rfl
      obtain rfl := List.mem_singleton.mp g
      simp only [t,b,both_val,yz,← e]
    · contradiction
  · obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt base.1)
    have f := ticket_fork j mem
    rw [hd] at f
    obtain ⟨_,_,_,e,_,_,ch⟩ := f.entry j.vs j.ns
    have ax := (e.axis j.vs j.ns j.va j.ha).1
    simp only [actualBins,t,both_val,hd,Nat.succ_sub_one]
    exact (j.adj.actual_bins ax ch).2
#print axioms ticket_values

-- A successful pair test supplies the original allowed/fit hypotheses. No l
-- witness is needed to justify the first outer sum, including its failure.
theorem outer_input (j : Job T W) {x : Ticket} (mem : x∈tickets j)
    {d : Nat} (hd : x.2.h=d+1) (r z : Pay)
    (ok : (allowedTest (j.adj.vectors W.holes (ascent T x.2.y 1) x.2.y).sizeG
      (j.adj.otherSize W.holes W.robot x.2.y d) d r z).2=true)
    (fit : (fitsTest (actualBins j x) r z).2=true)
    (k : Nat) (idx : k<(cppPrefix (cppRow (actualBins j x) d r z true)).length)
    (width : k<initWidth T W.robot W.holes) :
    let v := actualBins j x
    let p := (price v d x.2.base r z).2
    let a := (cppPrefix (cppRow v d r z true))[k]?.getD 0
    allowed T x.2.y (d+1) r z ∧ v.fits (payCounts r z) ∧ 0≤p ∧
      fits32 (p+a+k+payFront r z) := by
  have f := ticket_fork j mem
  rw [hd] at f
  obtain ⟨_,_,_,e,_,_,_⟩ := f.entry j.vs j.ns
  have ax := (e.axis j.vs j.ns j.va j.ha).1
  have c := (allowed_val ..).mp ok
  have legal := (j.adj.allowed_spec W.holes ax r z).mp c
  have bins := (ticket_values j mem).2.1
  rw [hd] at bins
  have fits := (fits_val ..).mp fit
  rw [bins] at fits idx
  rw [cppPrefix_len] at idx
  have adm : admissible (forkDepths T W.holes x.2.y W.robot (d+1) x.2.m x.2.g)
      (d+1) r z k 0 := by
    refine ⟨fits,?_,Nat.zero_le _⟩
    rw [(row_perm _ d r z true (fun h => (c.2.1 h).1)).length_eq]
    omega
  have u := grid_before j mem hd r z legal adm width
  simp only [bins,price_val]
  exact ⟨legal,fits,u.1,u.2.2.2.1⟩
#print axioms outer_input

theorem station_prefix {n K H i B : Nat} {r : Layer} {rs : List Layer} {L : Calls}
    (f : CppAt n K H i (r::rs) L) (u : Located a n i (r::rs)) (st : Station r)
    (bit : r.canStop≤1) (init : Option Label) (k : Nat) :
    let raw := commits (stationCode r (a.count targets (i+1)) (a.count holes (i+1)) L)
    ActivePrefix init a K H i B rs (raw.take k) := by
  have v := Located.next (cs:=[r]) (rs:=rs) u
  simp only [station_raw,v.station]
  exact f.station_history u st bit init B k
#print axioms station_prefix

end P2775Temporal.Scan.TraceFinal
