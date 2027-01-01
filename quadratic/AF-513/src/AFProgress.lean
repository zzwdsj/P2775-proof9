import AFOrdinaryShort
namespace AFProgress
open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)
open AFPrice AFPricePhysical AFMain

-- The actual proof invariant of AF_PROOF §6.2 is NOT arbitrary globally
-- optimal labels at every interior cut. It is a restartable cut or an
-- explicitly certified short tail. This avoids overstrong LocalContract.
structure Policy where
  threshold : Nat→Int
  blockFirst : Nat→Int→Bool
  window : Nat→List Layer
  position : Nat→Int

def Anchor (P:Policy) (C:Cuts) (q:Tagged):Prop :=
  q.1=0∨q.1=C.count∨q.2.state.a+q.2.state.l≤P.threshold q.1∨
    q.2.state.b≤32∨P.blockFirst q.1 (q.2.state.a+q.2.state.l)=true

def Short (T:RootedTree) (s:Nat) (A:Holes) (C:Cuts) (P:Policy) (B:Nat) (q:Tagged):Prop :=
  Real T s A C q∧∃ qs w c tail n,RawTrace q.2.state qs w c∧w.b=0∧
    C.post q.1=qs.map Raw.r++tail∧
    AFSelection.Actual.stationTotal qs≤6∧
    (∃ rest,P.window q.1=qs.map Raw.r++rest)∧Run w tail n∧
    q.2.cost+c+n+T.dep s≤B

def Ready (T:RootedTree) (s:Nat) (A:Holes) (C:Cuts) (P:Policy) (B:Nat) (q:Tagged):Prop :=
  (Anchor P C q∧Good T s A C B q)∨Short T s A C P B q

theorem short_good {T:RootedTree} {s B:Nat} {A:Holes} {C:Cuts} {P:Policy} {q:Tagged}
    (h:Short T s A C P B q):Good T s A C B q:=by
  obtain ⟨hr,qs,w,c,tail,n,ht,hz,he,_,_,hg,hcost⟩:=h
  have hfull:=AFShort.rawTrace_append_run ht hg
  rw [←he] at hfull
  exact ⟨hr,c+n,hfull,by omega⟩

theorem ready_good {T:RootedTree} {s B:Nat} {A:Holes} {C:Cuts} {P:Policy} {q:Tagged}
    (h:Ready T s A C P B q):Good T s A C B q:=by
  rcases h with ⟨_,h⟩|h
  · exact h
  · exact short_good h

theorem short_band {T:RootedTree} {s B:Nat} {A:Holes} {C:Cuts} {P:Policy} {q:Tagged}
    (h:Short T s A C P B q):
    AFOrdinaryShort.ordinaryKeep (q.2.state.a+q.2.state.l) q.2.state.b
      (P.threshold q.1) (AFSelection.Actual.fullPriceList (P.position q.1) (P.window q.1)).length
      (P.blockFirst q.1 (q.2.state.a+q.2.state.l)):=by
  obtain ⟨_,qs,w,c,tail,n,tr,hzero,he,hstations,hw,hr,hcost⟩:=h
  exact AFOrdinaryShort.short_kept tr hzero hstations _ hw _ _

-- Local contract uses actual special readiness at entry/exit. Still
-- conditional on the concrete checked dispatcher, not on final correctness.
structure ProgressContract (T:RootedTree) (s:Nat) (A:Holes) (C:Cuts) (P:Policy) (M:MainStep):Prop where
  normalizeReal : ∀ i<C.count,∀ xs,(∀ e∈xs,Real T s A C (i,e))→∀ e∈M.normalize i xs,Real T s A C (i,e)
  ordinaryReal : ∀ i<C.count,∀ xs,(∀ e∈xs,Real T s A C (i,e))→∀ e∈M.ordinary i xs,Real T s A C (i+1,e)
  segmentReal : ∀ i<C.count,∀ xs,(∀ e∈xs,Real T s A C (i,e))→∀ q∈M.segments i xs,i<q.1∧Real T s A C q
  normalizeCover : ∀ i<C.count,∀ xs B,(∀ e∈xs,Real T s A C (i,e))→AFGlobal.PhysicalOpt T s A B→
    (∃ e∈xs,Ready T s A C P B (i,e))→∃ e∈M.normalize i xs,Ready T s A C P B (i,e)
  dispatchCover : ∀ i<C.count,∀ xs B,(∀ e∈xs,Real T s A C (i,e))→AFGlobal.PhysicalOpt T s A B→
    (∃ e∈xs,Ready T s A C P B (i,e))→
    ∃ q∈(M.ordinary i xs).map (fun e=>(i+1,e))++M.segments i xs,Ready T s A C P B q

theorem advance_real {T:RootedTree} {s:Nat} {A:Holes} {C:Cuts} {P:Policy} {M:MainStep}
    (L:ProgressContract T s A C P M) {i:Nat} (hi:i<C.count) {xs:List Tagged}
    (h:AllReal T s A C i xs):AllReal T s A C (i+1) (M.advance i xs):=by
  have ht:∀ e∈current i xs,Real T s A C (i,e):=fun e he=>(h _ (mem_at.mp he)).2
  have norm:=L.normalizeReal i hi (current i xs) ht
  intro q hq
  rcases List.mem_append.mp hq with old|new
  · obtain ⟨hm,hgt⟩:=List.mem_filter.mp old
    exact ⟨by simpa using hgt,(h q hm).2⟩
  · rcases List.mem_append.mp new with plain|jump
    · obtain ⟨e,he,rfl⟩:=List.mem_map.mp plain
      exact ⟨Nat.le_refl _,L.ordinaryReal i hi _ norm e he⟩
    · exact L.segmentReal i hi _ norm q jump

theorem advance_ready {T:RootedTree} {s B:Nat} {A:Holes} {C:Cuts} {P:Policy} {M:MainStep}
    (L:ProgressContract T s A C P M) {i:Nat} (hi:i<C.count) {xs:List Tagged}
    (h:AllReal T s A C i xs) (opt:AFGlobal.PhysicalOpt T s A B)
    (g:∃ q∈xs,Ready T s A C P B q):∃ q∈M.advance i xs,Ready T s A C P B q:=by
  obtain ⟨q,hq,hg⟩:=g
  have hpos: i≤q.1:=(h q hq).1
  by_cases later:i<q.1
  · exact ⟨q,List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hq,by simp [later]⟩)),hg⟩
  · have eq:q.1=i:=by omega
    rcases q with ⟨j,e⟩
    simp at eq
    subst j
    have ht:∀ e∈current i xs,Real T s A C (i,e):=fun e he=>(h _ (mem_at.mp he)).2
    have good:=L.normalizeCover i hi (current i xs) B ht opt ⟨e,mem_at.mpr hq,hg⟩
    obtain ⟨x,hx,hxg⟩:=L.dispatchCover i hi _ B (L.normalizeReal i hi _ ht) opt good
    exact ⟨x,List.mem_append.mpr (.inr hx),hxg⟩

theorem run_real {T:RootedTree} {s:Nat} {A:Holes} {C:Cuts} {P:Policy} {M:MainStep}
    (L:ProgressContract T s A C P M) {i k:Nat} (hk:i+k≤C.count) {xs:List Tagged}
    (h:AllReal T s A C i xs):AllReal T s A C (i+k) (M.run i k xs):=by
  induction k generalizing i xs with
  | zero=>simpa [MainStep.run] using h
  | succ k ih=>
    have hnext:=advance_real L (by omega : i<C.count) h
    have hh:=ih (i:=i+1) (xs:=M.advance i xs) (by omega) hnext
    simpa [MainStep.run,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh

theorem run_ready {T:RootedTree} {s B:Nat} {A:Holes} {C:Cuts} {P:Policy} {M:MainStep}
    (L:ProgressContract T s A C P M) {i k:Nat} (hk:i+k≤C.count) {xs:List Tagged}
    (h:AllReal T s A C i xs) (opt:AFGlobal.PhysicalOpt T s A B)
    (g:∃ q∈xs,Ready T s A C P B q):∃ q∈M.run i k xs,Ready T s A C P B q:=by
  induction k generalizing i xs with
  | zero=>exact g
  | succ k ih=>
    exact ih (i:=i+1) (xs:=M.advance i xs) (by omega)
      (advance_real L (by omega) h) (advance_ready L (by omega) h opt g)

theorem run_budget_iff {T:RootedTree} {s B:Nat} {A:Holes} {C:Cuts} {P:Policy} {M:MainStep} {E:List Entry}
    (hrows:C.rows=rows T s A)
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (S:SeedSpec T s A E) (L:ProgressContract T s A C P M) :
    Finish T s B (M.run 0 C.count (seed E)) ↔ SolvesWithin T ⟨s,A⟩ B:=by
  have r:AllReal T s A C C.count (M.run 0 C.count (seed E)):=by
    simpa using run_real L (i:=0) (k:=C.count) (by omega) (seed_all_real S)
  constructor
  · intro f
    obtain ⟨q,_,g⟩:HasGood T s A C B _ := (finish_iff_has_good r).mp f
    exact good_physical hrows vs ns va ha g
  · intro sol
    obtain ⟨b,hb,hsol,opt⟩:=least_solution sol
    have af:AFBudget T ⟨s,A⟩ b:=by
      have h: s=T.root ∨ (s≠T.root∧AFBudget T ⟨s,A⟩ b):=(solves_af_iff (W:=⟨s,A⟩) vs va ha b).mp hsol
      exact (h.resolve_left ns).2
    obtain ⟨q,hq,hg⟩:=seed_has_good hrows S af
    have hzero:q.1=0:=by obtain ⟨e,he,rfl⟩:=List.mem_map.mp hq;rfl
    have g:∃ q∈seed E,Ready T s A C P b q:=⟨q,hq,.inl ⟨.inl hzero,hg⟩⟩
    obtain ⟨z,hz,hr⟩:=run_ready L (i:=0) (k:=C.count) (by omega) (seed_all_real S) opt g
    have hh:HasGood T s A C b _ :=⟨z,hz,ready_good hr⟩
    obtain ⟨q,hq,hfin,hcost⟩:Finish T s b _ := (finish_iff_has_good r).mpr hh
    exact ⟨q,hq,hfin,by omega⟩

#print axioms short_good
#print axioms short_band
#print axioms advance_ready
#print axioms run_ready
#print axioms run_budget_iff
end AFProgress
