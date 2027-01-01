import AFActualFinish
import AFStageCausal
namespace P2775Temporal.AFBridge
open P2775Temporal P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (layerRows LayerUnit beforeAt afterAt)
open AFPricePhysical AFMainLocal

def resultSpec (T:RootedTree) (W:World) (ans:Int) : Prop :=
    (ans=(-1:Int)∧∀ B:Nat,¬SolvesWithin T W B)∨
    (∃ B:Nat,ans=B∧SolvesWithin T W B∧∀ C:Nat,C<B→¬SolvesWithin T W C)

theorem output_from_all_budgets {T:RootedTree} {W:World} {ans:Int}
    (shape:ans=(-1:Int)∨0≤ans)
    (eq:∀ B:Nat,(0≤ans∧ans≤(B:Int))↔SolvesWithin T W B) :
    resultSpec T W ans := by
  rcases shape with h|h
  · exact .inl ⟨h,fun B sol=>by have p:=(eq B).mpr sol;omega⟩
  · let B:=ans.toNat
    have cast:(B:Int)=ans:=Int.toNat_of_nonneg h
    refine .inr ⟨B,cast.symm,(eq B).mp ⟨h,by omega⟩,?_⟩
    intro C c sol
    have le:=(eq C).mpr sol
    omega

theorem finish_result_shape {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) :
    let ans:=finishResult (T.dep s) L.terminal (exactSourceFinal G s A L)
    ans=(-1:Int)∨0≤ans := by
  have b:=source_finish_best_bounds G vs ns va ha nmax L eq
  unfold finishResult
  dsimp only
  split
  · exact .inl rfl
  · exact .inr (by omega)

theorem physical_terminal_if_real {T:RootedTree} {s B:Nat} {A:Holes} {L:AFSourceLayout.Layout}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (eq:L.rows=Scan.rows T s A)
    (v:Label) (real:RealEntry T s A (beforeAt L.leading L.units L.units.length) (asEntry v))
    (c:Int) (run:Run v.v [L.terminal] c) (le:v.c+c+T.dep s≤B) :
    SolvesWithin T ⟨s,A⟩ B := by
  have hrows:Scan.rows T s A=beforeAt L.leading L.units L.units.length++[L.terminal]:=by
    rw [←eq,AFSourceLayout.rows_eq]
    simp [beforeAt]
  obtain ⟨n,sol,nle⟩:=physical_from_real_entry vs ns va ha hrows real run
  change (n:Int)≤v.c+c+T.dep s at nle
  exact AFMain.solve_weaken sol (by omega)

theorem source_output_sound_if_real {T:RootedTree} {s B:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (real:∀ v∈exactSourceFinal G s A L,RealEntry T s A (beforeAt L.leading L.units L.units.length) (asEntry v))
    (ans:0≤finishResult (T.dep s) L.terminal (exactSourceFinal G s A L)∧
      finishResult (T.dep s) L.terminal (exactSourceFinal G s A L)≤(B:Int)) :
    SolvesWithin T ⟨s,A⟩ B := by
  obtain ⟨v,vm,c,run,le⟩:=(source_finish_budget (B:=B) G vs ns va ha nmax L eq).mp ans
  exact physical_terminal_if_real vs ns va ha eq v (real v vm) c run le

theorem source_output_spec_if_verified {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (real:∀ v∈exactSourceFinal G s A L,RealEntry T s A (beforeAt L.leading L.units L.units.length) (asEntry v))
    (cover:∀ B:Nat,SolvesWithin T ⟨s,A⟩ B→
      ∃ v∈exactSourceFinal G s A L,∃ c,Run v.v [L.terminal] c∧v.c+c+T.dep s≤B) :
    resultSpec T ⟨s,A⟩ (finishResult (T.dep s) L.terminal (exactSourceFinal G s A L)) := by
  apply output_from_all_budgets (finish_result_shape G vs ns va ha nmax L eq)
  intro B
  constructor
  · exact source_output_sound_if_real G vs ns va ha nmax L eq real
  · intro h
    exact (source_finish_budget (B:=B) G vs ns va ha nmax L eq).mpr (cover B h)

theorem root_case_spec {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (same:s=T.root) (va:ValidHoles T.cutTree A) (ha:A s=true) :
    resultSpec T ⟨s,A⟩ 0 := by
  have sol:SolvesWithin T ⟨s,A⟩ 0:=(solves_af_iff (W:=⟨s,A⟩) vs va ha 0).mpr (.inl same)
  exact .inr ⟨0,rfl,sol,by intro C c;omega⟩

theorem initial_site_ready {T:RootedTree} {s B:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (sol:SolvesWithin T ⟨s,A⟩ B) :
    AFStageCausal.LabelReal T s A L 0 (exactSourceInit G s A L) ∧
    AFStageCausal.ReadyAt T s A L B 0 (exactSourceInit G s A L) [] := by
  have real:AFStageCausal.LabelReal T s A L 0 (exactSourceInit G s A L):=by
    intro v vm
    simpa [beforeAt,layerRows] using initial_real G vs ns va ha nmax L eq v vm
  obtain ⟨v,vm,c,run,le⟩:=initial_complete G vs ns va ha nmax L eq sol
  have cap:trimCap T.vertices.length (exactSourceInit G s A L):=(exact_source_valid G vs ns va ha nmax L eq).1
  have kcap: key v.v≤(T.vertices.length:Int):=(cap v vm).2.1
  have good:AFMain.Good T s A L.cuts B (L.offset+0,asEntry v):=
    (AFStageReady.site_good T s A L B 0 (by omega) (asEntry v)).mpr ⟨real v vm,c,greedy_sound run,le⟩
  have anchor:AFProgress.Anchor (AFStageReady.policy T.vertices.length L) L.cuts (L.offset+0,asEntry v):=by
    apply (AFStageReady.site_anchor _ _ _ _).mpr
    right;right;left
    change key v.v≤AFZeroSmall.thresholdAt T.vertices.length L.units 0
    simpa [AFZeroSmall.thresholdAt] using kcap
  exact ⟨real,.inl ⟨v,vm,.inl ⟨anchor,good⟩⟩⟩

theorem final_real_of_pair {T:RootedTree} {s:Nat} {A:Holes} (G:Scan.Adj T) (L:AFSourceLayout.Layout)
    (fr:AFStageCausal.LabelReal T s A L L.units.length (exactSourceFinalPair G s A L).1)
    (wr:AFStageCausal.WritesReal T s A L (exactSourceFinalPair G s A L).2) :
    ∀ v∈exactSourceFinal G s A L, RealEntry T s A (beforeAt L.leading L.units L.units.length) (asEntry v) := by
  intro v vm
  unfold exactSourceFinal at vm
  rcases List.mem_append.mp vm with m|m
  · exact fr v m
  · exact AFStageCausal.read_real wr v m

theorem final_ready_to_run {T:RootedTree} {s B:Nat} {A:Holes} {L:AFSourceLayout.Layout}
    {v:Label} (h:AFStageReady.siteReady T s A L B L.units.length (asEntry v)) :
    RealEntry T s A (beforeAt L.leading L.units L.units.length) (asEntry v)∧
    ∃ c,Run v.v [L.terminal] c ∧ v.c+c+T.dep s≤B := by
  have g:=AFProgress.ready_good h
  obtain ⟨real,c,run,le⟩:=(AFStageReady.site_good T s A L B L.units.length (by omega) (asEntry v)).mp g
  exact ⟨real,c,by simpa [afterAt] using run,le⟩

theorem final_ready_budget {T:RootedTree} {s B:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (fr:AFStageCausal.LabelReal T s A L L.units.length (exactSourceFinalPair G s A L).1)
    (wr:AFStageCausal.WritesReal T s A L (exactSourceFinalPair G s A L).2) :
    let ans:=finishResult (T.dep s) L.terminal (exactSourceFinal G s A L)
    (0≤ans∧ans≤(B:Int)) ↔
    AFStageCausal.ReadyAt T s A L B L.units.length (exactSourceFinalPair G s A L).1 (exactSourceFinalPair G s A L).2 := by
  dsimp only
  have fb:=source_finish_budget (B:=B) G vs ns va ha nmax L eq
  dsimp only at fb
  rw [fb]
  constructor
  · rintro ⟨v,vm,c,run,le⟩
    have r:=final_real_of_pair G L fr wr v vm
    have ready:AFStageReady.siteReady T s A L B L.units.length (asEntry v):=AFStageReady.terminal_ready r run le
    unfold exactSourceFinal at vm
    rcases List.mem_append.mp vm with m|m
    · exact .inl ⟨v,m,ready⟩
    · obtain ⟨w,wm,dst,rfl⟩:=(inbox_members _ _ _).mp m
      exact .inr ⟨w,wm,by omega,by rw [dst,←AFStageCausal.decode_entry];exact ready⟩
  · intro r
    obtain ⟨v,vm,ready⟩:=AFStageCausal.ready_final wr r
    have h:=final_ready_to_run ready
    exact ⟨v,vm,h.2⟩

#print axioms root_case_spec
#print axioms initial_site_ready
#print axioms final_real_of_pair
#print axioms final_ready_to_run
#print axioms final_ready_budget
#print axioms output_from_all_budgets
#print axioms finish_result_shape
#print axioms physical_terminal_if_real
#print axioms source_output_sound_if_real
#print axioms source_output_spec_if_verified
end P2775Temporal.AFBridge