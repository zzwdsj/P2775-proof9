import EntryInterface
import AFSourceLocalTicket
import AFPhysicalTerminal
namespace P2775Temporal.AFBridge
open P2775Temporal P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local Scan
open AFPricePhysical AFMain AFMainLocal AFProgress

theorem fast_seed_real (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {v:Label} (m:v∈wholeFastLabels G s A) :
    RealEntry T s A [] (asEntry v) := by
  obtain ⟨a,l,b,e⟩:=emitted_nat _ _ _ _ m
  have eq:v=Label.mk ⟨a,l,b⟩ v.c:=by cases v; simp_all
  have h:EBest G s A a l b v.c:=
    (entrance_label_exact G vs ns va ha a l b v.c).mp (by rw [←eq];exact (whole_fast_label_exact G vs ns ha v).mp m)
  have full:FullLabel G s A (Label.mk ⟨a,l,b⟩ v.c):=(EBest_exact G vs ns va ha).mp h |>.1
  rw [←eq] at full
  obtain ⟨t,p,offer,ve,ce⟩:=full
  have ar:ArithmeticOffer T s A t p:=(code_offer_iff vs ns va ha).mp (init_offer_sound G vs ns offer)
  refine ⟨t,p,[],0,ar,rfl,?_,?_⟩
  · change AFSelection.Actual.RawTrace (initial t) [] v.v 0
    rw [ve]
    exact .nil _
  · change v.c=(p:Int)+0
    omega

theorem fast_seed_ready (G : Scan.Adj T) {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {C:Cuts} (rowsEq:C.rows=Scan.rows T s A) (P:AFProgress.Policy)
    (sol:SolvesWithin T ⟨s,A⟩ B) :
    ∃ v∈wholeFastLabels G s A, Ready T s A C P B (0,asEntry v) := by
  obtain ⟨v,m,c,g,fee⟩:=(solves_whole_fast_entry (W:=⟨s,A⟩) G vs ns va ha B).mp sol
  refine ⟨v,m,.inl ⟨.inl rfl,⟨⟨Nat.zero_le _,?_⟩,c,?_,?_⟩⟩⟩
  · rw [C.start_pre]
    exact fast_seed_real G vs ns va ha m
  · change Run v.v (C.post 0) c
    rw [C.start_post,rowsEq]
    exact greedy_sound g
  · exact fee

-- Lines 590-596: the depth vector is a prefix array with leading zero.
def finishEligible (r:Layer) (v:Label) : Prop :=
  v.v.l=0 ∧ v.v.a≤1 ∧ 0≤AFPhysicalTerminal.finishM r v.v ∧
    AFPhysicalTerminal.finishM r v.v≤(r.side.length:Int)

def finishCandidate (r:Layer) (v:Label) : Option Int :=
  if v.v.l=0 ∧ v.v.a≤1 ∧ 0≤AFPhysicalTerminal.finishM r v.v ∧
    AFPhysicalTerminal.finishM r v.v≤(r.side.length:Int)
  then some (v.c+AFPhysicalTerminal.finishFee r v.v) else none

def finishInf : Int := 1000000000
def finishCell (r:Layer) (v:Label) := (finishCandidate r v).getD finishInf
def finishBest (r:Layer) (fs:List Label) := fs.foldl (fun b v=>min b (finishCell r v)) finishInf
def finishResult (D:Nat) (r:Layer) (fs:List Label) :=
  let best:=finishBest r fs
  if best=finishInf then (-1:Int) else best+D

theorem finish_candidate_exact (r:Layer) (v:Label) (h:r.terminal=true) (hv:Valid v.v) (cost:Int) :
    finishCandidate r v=some cost ↔ ∃ c,Run v.v [r] c ∧ cost=v.c+c := by
  rw [show (∃ c,Run v.v [r] c ∧ cost=v.c+c) ↔
      ∃ c,(AFPhysicalTerminal.finishOK r v.v∧c=AFPhysicalTerminal.finishFee r v.v)∧cost=v.c+c from by
    simp [AFPhysicalTerminal.terminal_exact r v.v h]]
  unfold finishCandidate AFPhysicalTerminal.finishOK
  split
  · rename_i ok
    simpa [hv,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2] using (show
      v.c+AFPhysicalTerminal.finishFee r v.v=cost ↔ cost=v.c+AFPhysicalTerminal.finishFee r v.v from eq_comm)
  · rename_i bad
    simp [hv]
    intro x h1 h2 h3 h4 _ _
    exact bad ⟨h1,h2,h3,h4⟩

theorem finish_fold_budget (r:Layer) (xs:List Label) (base B:Int) :
    xs.foldl (fun b v=>min b (finishCell r v)) base≤B ↔
    base≤B∨∃ v∈xs,finishCell r v≤B := by
  induction xs generalizing base with
  | nil=>simp
  | cons v xs ih=>
    rw [List.foldl_cons,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h|⟨w,wm,wc⟩)
      · by_cases a:base≤finishCell r v
        · exact .inl (by simpa [Int.min_def,a] using h)
        · exact .inr ⟨v,.inl rfl,by simpa [Int.min_def,a] using h⟩
      · exact .inr ⟨w,.inr wm,wc⟩
    · rintro (h|⟨w,wm,wc⟩)
      · exact .inl (Int.le_trans (Int.min_le_left _ _) h)
      · rcases wm with rfl|wm
        · exact .inl (Int.le_trans (Int.min_le_right _ _) wc)
        · exact .inr ⟨w,wm,wc⟩

theorem finish_best_budget (r:Layer) (xs:List Label) (B:Int) (low:B<finishInf) :
    finishBest r xs≤B ↔ ∃ v∈xs,∃ c,finishCandidate r v=some c∧c≤B := by
  unfold finishBest
  rw [finish_fold_budget]
  simp only [show ¬finishInf≤B by omega,false_or]
  constructor
  · rintro ⟨v,vm,vc⟩
    unfold finishCell at vc
    cases h:finishCandidate r v with
    | none=>simp [h] at vc;omega
    | some c=>exact ⟨v,vm,c,h,by simpa [h] using vc⟩
  · rintro ⟨v,vm,c,h,le⟩
    exact ⟨v,vm,by simpa [finishCell,h] using le⟩

theorem finish_best_run (r:Layer) (xs:List Label) (B:Int) (low:B<finishInf)
    (h:r.terminal=true) (valid:∀ v∈xs,Valid v.v) :
    finishBest r xs≤B ↔ ∃ v∈xs,∃ c,Run v.v [r] c∧v.c+c≤B := by
  rw [finish_best_budget r xs B low]
  constructor
  · rintro ⟨v,vm,c,ce,le⟩
    obtain ⟨a,run,eq⟩:=(finish_candidate_exact r v h (valid v vm) c).mp ce
    exact ⟨v,vm,a,run,by omega⟩
  · rintro ⟨v,vm,c,run,le⟩
    exact ⟨v,vm,v.c+c,(finish_candidate_exact r v h (valid v vm) _).mpr ⟨c,run,rfl⟩,le⟩

#print axioms fast_seed_real
#print axioms fast_seed_ready
#print axioms finish_candidate_exact
#print axioms finish_fold_budget
#print axioms finish_best_budget
#print axioms finish_best_run
end P2775Temporal.AFBridge