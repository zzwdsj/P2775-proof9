import AFSelectorBridge
import AFDirectory
namespace AFMain
open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)
open AFPrice AFPricePhysical

-- A cut schedule names the actual prefix length covered by an inbox index.
-- At index C.count no rows remain (the finish operation is then only an
-- exact completed-state test). Entrance may be cut zero before first corridor.
structure Cuts where
  count : Nat
  pos : Nat→Nat
  rows : List Layer
  zero : pos 0=0
  last : pos count=rows.length
  le : ∀ i≤count,pos i≤rows.length
  inc : ∀ i<count,pos i<pos (i+1)

def Cuts.pre (C:Cuts) (i:Nat):List Layer := C.rows.take (C.pos i)
def Cuts.post (C:Cuts) (i:Nat):List Layer := C.rows.drop (C.pos i)
theorem Cuts.split (C:Cuts) (i:Nat):C.pre i++C.post i=C.rows:=List.take_append_drop ..
theorem Cuts.end_post (C:Cuts):C.post C.count=[]:=by simp [Cuts.post,C.last]
theorem Cuts.start_pre (C:Cuts):C.pre 0=[]:=by simp [Cuts.pre,C.zero]
theorem Cuts.start_post (C:Cuts):C.post 0=C.rows:=by simp [Cuts.post,C.zero]

abbrev Tagged := Nat×Entry

def Real (T:RootedTree) (s:Nat) (A:Holes) (C:Cuts) (q:Tagged):Prop :=
  q.1≤C.count∧RealEntry T s A (C.pre q.1) q.2

def Good (T:RootedTree) (s:Nat) (A:Holes) (C:Cuts) (B:Nat) (q:Tagged):Prop :=
  Real T s A C q ∧ ∃ c,Run q.2.state (C.post q.1) c ∧ q.2.cost+c+T.dep s≤B

def pending (i:Nat) (xs:List Tagged):List Tagged := xs.filter (fun q=>decide (i<q.1))
def current (i:Nat) (xs:List Tagged):List Entry := (xs.filter (fun q=>q.1==i)).map Prod.snd

theorem mem_at {i:Nat} {xs:List Tagged} {e:Entry}:e∈current i xs↔(i,e)∈xs:=by
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp h
    obtain ⟨hm,he⟩:=List.mem_filter.mp hq
    have he':q.1=i:=beq_iff_eq.mp he
    rcases q with ⟨j,u⟩
    simp at he'
    subst j
    exact hm
  · intro h
    exact List.mem_map.mpr ⟨(i,e),List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩

-- AF.cpp:743-775: current inbox and preceding ordinary result enter a
-- directory, normalize, then disjoint ordinary and future segment outputs.
-- The physical model of append-to-future uses a flat list, not the runtime cost model.
structure MainStep where
  normalize : Nat→List Entry→List Entry
  ordinary : Nat→List Entry→List Entry
  segments : Nat→List Entry→List Tagged

def MainStep.dispatch (M:MainStep) (i:Nat) (xs:List Entry):List Tagged :=
  let ys:=M.normalize i xs
  (M.ordinary i ys).map (fun e=>(i+1,e))++M.segments i ys

def MainStep.advance (M:MainStep) (i:Nat) (xs:List Tagged):List Tagged :=
  pending i xs++M.dispatch i (current i xs)

-- The local unoptimized semantic specification is intentionally independent
-- of the final answer. Each condition is checked current a single cut. 
structure LocalContract (T:RootedTree) (s:Nat) (A:Holes) (C:Cuts) (M:MainStep):Prop where
  normalizeReal : ∀ i<C.count, ∀ xs, (∀ e∈xs,Real T s A C (i,e)) →
    ∀ e∈M.normalize i xs, Real T s A C (i,e)
  normalizeCover : ∀ i<C.count, ∀ xs B, (∀ e∈xs,Real T s A C (i,e)) →
    (∃ e∈xs,Good T s A C B (i,e)) → ∃ e∈M.normalize i xs,Good T s A C B (i,e)
  ordinaryReal : ∀ i<C.count, ∀ xs, (∀ e∈xs,Real T s A C (i,e)) →
    ∀ e∈M.ordinary i xs, Real T s A C (i+1,e)
  segmentReal : ∀ i<C.count, ∀ xs, (∀ e∈xs,Real T s A C (i,e)) →
    ∀ q∈M.segments i xs, i<q.1∧Real T s A C q
  -- Completeness current a true globally minimal path only: the exact physical
  -- exchange eliminates inputs discarded by the ordinary band and long jumps.
  cover : ∀ i<C.count, ∀ xs B, (∀ e∈xs,Real T s A C (i,e)) →
    AFGlobal.PhysicalOpt T s A B →
    (∃ e∈xs,Good T s A C B (i,e)) →
    ∃ q∈(M.ordinary i xs).map (fun e=>(i+1,e))++M.segments i xs,Good T s A C B q

def AllReal (T:RootedTree) (s:Nat) (A:Holes) (C:Cuts) (i:Nat) (xs:List Tagged):Prop :=
  ∀ q∈xs,i≤q.1∧Real T s A C q

def HasGood (T:RootedTree) (s:Nat) (A:Holes) (C:Cuts) (B:Nat) (xs:List Tagged):Prop :=
  ∃ q∈xs,Good T s A C B q

theorem advance_all_real {T:RootedTree} {s:Nat} {A:Holes} {C:Cuts} {M:MainStep}
    (L:LocalContract T s A C M) {i:Nat} (hi:i<C.count) {xs:List Tagged}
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
    · have hh:=L.segmentReal i hi _ norm q jump
      exact ⟨hh.1,hh.2⟩

theorem advance_covers {T:RootedTree} {s:Nat} {A:Holes} {C:Cuts} {M:MainStep}
    (L:LocalContract T s A C M) {i B:Nat} (hi:i<C.count) {xs:List Tagged}
    (h:AllReal T s A C i xs) (opt:AFGlobal.PhysicalOpt T s A B)
    (g:HasGood T s A C B xs):HasGood T s A C B (M.advance i xs):=by
  obtain ⟨q,hq,hg⟩:=g
  have hpos: i≤q.1:=(h q hq).1
  by_cases later:i<q.1
  · exact ⟨q,List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hq,by simp [later]⟩)),hg⟩
  · have eq:q.1=i:=by omega
    rcases q with ⟨j,e⟩
    simp at eq
    subst j
    have ht:∀ e∈current i xs,Real T s A C (i,e):=fun e he=>(h _ (mem_at.mp he)).2
    have good:=L.normalizeCover i hi (current i xs) B ht ⟨e,mem_at.mpr hq,hg⟩
    obtain ⟨x,hx,hxg⟩:=L.cover i hi _ B (L.normalizeReal i hi _ ht) opt good
    exact ⟨x,List.mem_append.mpr (.inr hx),hxg⟩

def MainStep.run (M:MainStep) (i:Nat) : Nat→List Tagged→List Tagged
  | 0,xs=>xs
  | k+1,xs=>M.run (i+1) k (M.advance i xs)

theorem run_real {T:RootedTree} {s:Nat} {A:Holes} {C:Cuts} {M:MainStep}
    (L:LocalContract T s A C M) {i k:Nat} (hk:i+k≤C.count) {xs:List Tagged}
    (h:AllReal T s A C i xs):AllReal T s A C (i+k) (M.run i k xs):=by
  induction k generalizing i xs with
  | zero=>simpa [MainStep.run] using h
  | succ k ih=>
    have hnext:=advance_all_real L (by omega : i<C.count) h
    have hh:=ih (i:=i+1) (xs:=M.advance i xs) (by omega) hnext
    simpa [MainStep.run,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh

theorem run_covers {T:RootedTree} {s:Nat} {A:Holes} {C:Cuts} {M:MainStep}
    (L:LocalContract T s A C M) {i k B:Nat} (hk:i+k≤C.count) {xs:List Tagged}
    (h:AllReal T s A C i xs) (opt:AFGlobal.PhysicalOpt T s A B)
    (g:HasGood T s A C B xs):HasGood T s A C B (M.run i k xs):=by
  induction k generalizing i xs with
  | zero=>exact g
  | succ k ih=>
    exact ih (i:=i+1) (xs:=M.advance i xs) (by omega)
      (advance_all_real L (by omega) h) (advance_covers L (by omega) h opt g)

def Finish (T:RootedTree) (s:Nat) (B:Nat) (xs:List Tagged):Prop :=
  ∃ q∈xs,Finished q.2.state∧q.2.cost+T.dep s≤B

theorem finish_iff_has_good {T:RootedTree} {s:Nat} {A:Holes} {C:Cuts} {B:Nat}
    {xs:List Tagged} (real:AllReal T s A C C.count xs):Finish T s B xs↔HasGood T s A C B xs:=by
  have pos (q:Tagged) (h:q∈xs):q.1=C.count:=by
    have hh:=real q h
    unfold Real at hh
    omega
  constructor
  · rintro ⟨q,hq,hfin,hcost⟩
    have heq:C.post q.1=[]:=by rw [pos q hq,C.end_post]
    refine ⟨q,hq,(real q hq).2,0,?_,by omega⟩
    rw [heq];exact .nil hfin
  · rintro ⟨q,hq,_,c,g,hcost⟩
    have heq:C.post q.1=[]:=by rw [pos q hq,C.end_post]
    rw [heq] at g
    cases g with
    | nil hfin=>exact ⟨q,hq,hfin,by omega⟩

#print axioms advance_all_real
#print axioms advance_covers
#print axioms run_real
#print axioms run_covers
#print axioms finish_iff_has_good

-- Exact arithmetic entrance enumeration. The established AFWholeFastEntry
-- interface can discharge this at an initial cut (before leading corridor).
def SeedSpec (T:RootedTree) (s:Nat) (A:Holes) (E:List Entry):Prop :=
  (∀ e∈E,RealEntry T s A [] e) ∧
  (∀ t p,ArithmeticOffer T s A t p→ ⟨initial t,p⟩∈E)

def seed (E:List Entry):List Tagged := E.map (fun e=>(0,e))

theorem seed_all_real {T:RootedTree} {s:Nat} {A:Holes} {C:Cuts} {E:List Entry}
    (h:SeedSpec T s A E):AllReal T s A C 0 (seed E):=by
  intro q hq
  obtain ⟨e,he,rfl⟩:=List.mem_map.mp hq
  refine ⟨Nat.le_refl _,Nat.zero_le _,?_⟩
  rw [C.start_pre]
  exact h.1 _ he

theorem seed_has_good {T:RootedTree} {s B:Nat} {A:Holes} {C:Cuts} {E:List Entry}
    (hrows:C.rows=rows T s A)
    (h:SeedSpec T s A E) (g:AFBudget T ⟨s,A⟩ B):
    HasGood T s A C B (seed E):=by
  obtain ⟨t,p,f,ho,⟨n,hn,run⟩,cost⟩:=g
  let e:Entry:=⟨initial t,p⟩
  have he:e∈E:=h.2 _ _ ho
  have hm:(0,e)∈seed E:=List.mem_map.mpr ⟨e,he,rfl⟩
  refine ⟨(0,e),hm,(seed_all_real (C:=C) h _ hm).2,n,?_,?_⟩
  · change Run (initial t) (C.post 0) n
    rw [C.start_post,hrows]
    exact greedy_sound run
  · change (p:Int)+n+(T.dep s:Int)≤B
    change p+f+T.dep s≤B at cost
    omega

theorem solve_weaken {T:RootedTree} {W:World} {a b:Nat}
    (h:SolvesWithin T W a) (le:a≤b):SolvesWithin T W b:=by
  obtain ⟨t,o,l,ht,hp,hc⟩:=h
  exact ⟨t,o,l,ht,hp,by omega⟩

theorem good_physical {T:RootedTree} {s B:Nat} {A:Holes} {C:Cuts}
    (hrows:C.rows=rows T s A)
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {q:Tagged} (h:Good T s A C B q):SolvesWithin T ⟨s,A⟩ B:=by
  obtain ⟨⟨_,hr⟩,c,hc,hb⟩:=h
  have hp:rows T s A=C.pre q.1++C.post q.1:=by rw [C.split,hrows]
  obtain ⟨n,hs,hcost⟩:=physical_from_real_entry vs ns va ha hp hr hc
  exact solve_weaken hs (by omega)

theorem least_solution {T:RootedTree} {s B:Nat} {A:Holes}
    (h:SolvesWithin T ⟨s,A⟩ B):∃ b≤B,SolvesWithin T ⟨s,A⟩ b∧AFGlobal.PhysicalOpt T s A b:=by
  induction B using Nat.strongRecOn with
  | ind B ih=>
    classical
    by_cases lower:∃ b<B,SolvesWithin T ⟨s,A⟩ b
    · obtain ⟨b,hb,hs⟩:=lower
      obtain ⟨c,hc,hcs,opt⟩:=ih b hb hs
      exact ⟨c,by omega,hcs,opt⟩
    · refine ⟨B,Nat.le_refl _,h,?_⟩
      intro n hs
      exact Nat.le_of_not_gt (fun hn=>lower ⟨n,hn,hs⟩)

-- Global budget theorem; all assumptions are strictly local (fixed-cut
-- validity/coverage), exact entrance generation, and original tree validity.
-- Completeness uses a true minimum rather than assuming every budget path
-- already satisfies the high-stock canonical exchange invariants.
theorem run_budget_iff {T:RootedTree} {s B:Nat} {A:Holes} {C:Cuts} {M:MainStep} {E:List Entry}
    (hrows:C.rows=rows T s A)
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (S:SeedSpec T s A E) (L:LocalContract T s A C M) :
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
    have g:=seed_has_good hrows S af
    have step:=run_covers L (i:=0) (k:=C.count) (by omega) (seed_all_real S) opt g
    obtain ⟨q,hq,hfin,hcost⟩:Finish T s b _ := (finish_iff_has_good r).mpr step
    exact ⟨q,hq,hfin,by omega⟩

#print axioms seed_all_real
#print axioms seed_has_good
#print axioms least_solution
#print axioms run_budget_iff
end AFMain
