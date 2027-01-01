import RouteEquivalence

namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
variable {T : RootedTree} {y : Nat}

def ascent (T : RootedTree) (y : Nat) : Nat → Nat
  | 0 => y
  | i+1 => T.par (ascent T y i)

theorem ascent_level (hy : T.valid y) {i : Nat} (hi : i ≤ T.dep y) :
    T.valid (ascent T y i) ∧ T.dep (ascent T y i) + i = T.dep y := by
  induction i with
  | zero => exact ⟨hy,rfl⟩
  | succ i ih =>
    obtain ⟨v,h⟩ := ih (by omega)
    have ne : ascent T y i ≠ T.root := by
      intro eq
      rw [eq,T.root_depth] at h
      omega
    have := T.depth_step _ v ne
    exact ⟨T.parent_mem _ v ne,by rw [ascent]; omega⟩

theorem ascent_root (hy : T.valid y) : ascent T y (T.dep y) = T.root := by
  obtain ⟨v,h⟩ := ascent_level hy (Nat.le_refl _)
  apply Classical.byContradiction
  intro ne
  have := T.depth_step _ v ne
  omega


theorem ascent_spine (hy : T.valid y) : Spine T.cutTree (ascent T y) (T.dep y) := by
  let p := ascent T y
  have seg : ∀ i k, i+k ≤ T.dep y →
      Walk T.cutTree.edge (p i) (mainRange p i k) (p (i+k)) ∧
      (p i :: mainRange p i k).Nodup := by
    intro i k
    induction k generalizing i with
    | zero => intro _; exact ⟨.nil _,by simp [mainRange]⟩
    | succ k ih =>
      intro h
      obtain ⟨walk,nd⟩ := ih (i+1) (by omega)
      rw [mainRange_cons,show i+(k+1)=i+1+k by omega]
      obtain ⟨v,dep⟩ := ascent_level hy (show i ≤ T.dep y by omega)
      have ne : p i ≠ T.root := by
        intro eq
        change T.dep (p i) + i = _ at dep
        rw [eq,T.root_depth] at dep
        omega
      refine ⟨.cons (rooted_edge_to_cut T ⟨v,T.parent_mem _ v ne,.inl ⟨ne,rfl⟩⟩) walk,
        List.nodup_cons.mpr ⟨?_,nd⟩⟩
      intro mem
      rw [← mainRange_cons] at mem
      obtain ⟨j,lo,hi,eq⟩ := mainRange_mem.mp mem
      have dj := (ascent_level hy (show j ≤ T.dep y by omega)).2
      change T.dep (p i) + i = _ at dep
      rw [eq] at dep
      change T.dep (p j) + j = _ at dj
      omega
  refine ⟨fun i hi => (ascent_level hy hi).1,?_⟩
  intro i j hij hj
  obtain ⟨w,nd⟩ := seg i (j-i) (by omega)
  rw [Nat.add_sub_of_le hij] at w
  simpa [mainRange] using simple_is_geodesic w nd

def upWords (path : Nat → Nat) (n i : Nat) (P : List ParkEntry) :=
  ((frames n i none P).map (Frame.word path)).flatten

theorem up_park (path : Nat → Nat) (n i r z : Nat) (P : List ParkEntry) :
    upWords path n i ((r,z)::P) =
      mainRange path i (r-i) ++ [z,path r] ++ upWords path n r P := by
  cases P with
  | nil => simp [upWords,frames,Frame.word,frameWord,beginSteps,endSteps]
  | cons e P =>
    obtain ⟨s,w⟩ := e
    simp [upWords,frames,Frame.word,frameWord,beginSteps,endSteps]

theorem up_step {path : Nat → Nat} {n i : Nat} {P : List ParkEntry}
    (hi : i<n) (later : ∀ e ∈ P, i+1 < e.1) :
    upWords path n i P = path (i+1)::upWords path n (i+1) P := by
  cases P with
  | nil =>
    simp [upWords,frames,Frame.word,frameWord,beginSteps,endSteps]
    rw [show n-i=n-(i+1)+1 by omega,mainRange_cons]
  | cons e P =>
    obtain ⟨r,z⟩ := e
    have hr : i+1<r := later (r,z) (by simp)
    rw [up_park,up_park path n (i+1),show r-i=r-(i+1)+1 by omega,mainRange_cons]
    rfl


theorem continue_parks (hy : T.valid y) {prev u l}
    (h : Continue T.par T.root prev u l) (valid : ∀ x ∈ l, T.valid x)
    (i : Nat) (hi : i < T.dep y) (hp : prev = ascent T y i) (hu : u = ascent T y (i+1)) :
    ∃ P, ValidParks T.cutTree (ascent T y) (T.dep y) i P ∧
      upWords (ascent T y) (T.dep y) i P = u::l := by
  induction h generalizing i with
  | stop prev =>
    have hd := (ascent_level hy hi).2
    rw [← hu,T.root_depth] at hd
    refine ⟨[],by simp [ValidParks],?_⟩
    simp [upWords,frames,Frame.word,frameWord,beginSteps,endSteps,
      show T.dep y-i=0+1 by omega,mainRange_cons,← hu]
    rfl
  | step prev u k l ne pk cont ih =>
    have lt : i+1 < T.dep y := by
      apply Nat.lt_of_le_of_ne hi
      intro eq
      exact ne (hu.trans (by rw [show i+1=T.dep y from eq,ascent_root hy]))
    obtain ⟨P,hP,hw⟩ := ih (fun x hx => valid x (List.mem_append_right _ hx))
      (i+1) lt hu (by rw [hu]; rfl)
    cases pk with
    | none =>
      refine ⟨P,⟨fun e he => ⟨Nat.lt_trans (Nat.lt_succ_self i) (hP.1 e he).1,
        (hP.1 e he).2⟩,hP.2⟩,?_⟩
      rw [up_step hi (fun e he => (hP.1 e he).1),hw,← hu]
      rfl
    | some z child diff =>
      have vz := valid z (by simp)
      have vu : T.valid u := hu.symm ▸ (ascent_level hy hi).1
      have park : Parking T.cutTree (ascent T y) (T.dep y) (i+1) z := by
        refine ⟨by omega,lt,?_,?_,?_⟩
        · rw [← hu]
          exact rooted_edge_to_cut T ⟨vu,vz,.inr child⟩
        · simpa [hp] using diff
        · change z ≠ T.par (ascent T y (i+1))
          rw [← hu]
          have hz := T.depth_step z vz child.1
          rw [child.2] at hz
          have du := T.depth_step u vu ne
          intro eq
          rw [eq] at hz
          omega
      refine ⟨(i+1,z)::P,⟨?_,List.pairwise_cons.mpr ⟨fun e he => (hP.1 e he).1,hP.2⟩⟩,?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl|h
        · exact ⟨Nat.lt_succ_self _,park⟩
        · exact ⟨Nat.lt_trans (Nat.lt_succ_self i) (hP.1 e h).1,(hP.1 e h).2⟩
      · rw [up_park,hw,show i+1-i=0+1 by omega,mainRange_cons,← hu]
        rfl


-- A nonempty descent lists destinations, including the pivot exactly once.
inductive Descent (T : RootedTree) : Nat → List Nat → Nat → Prop where
  | last {s x} : Child T.par T.root s x → Descent T s [x] x
  | more {s x d y} : Child T.par T.root s x → Descent T x d y → Descent T s (x::d) y

theorem excursion_return {s x e l}
    (exc : Excursion T.par T.root s x e) (cont : Continue T.par T.root x s l) :
    ∃ d y u, Descent T s d y ∧ Straight T.par T.root y u ∧ e++l=d++u := by
  induction exc generalizing l with
  | @leaf s x h =>
    refine ⟨[x],x,s::l,.last h,?_,rfl⟩
    rw [← h.2] at cont ⊢
    exact .step x l h.1 cont
  | @more s x z m k h next park ih =>
    have c : Continue T.par T.root z x (k++[s]++l) := by
      rw [← h.2] at cont ⊢
      exact .step z x k l h.1 park cont
    obtain ⟨d,y,u,down,up,eq⟩ := ih c
    refine ⟨x::d,y,u,.more h down,up,?_⟩
    simp only [List.append_assoc,List.cons_append,List.nil_append] at eq ⊢
    rw [eq]


inductive Entry (T : RootedTree) (s : Nat) : List Nat → Nat → Prop where
  | direct : Entry T s [] s
  | rear {d y} : s ≠ T.root → Descent T s d y → Entry T s d y
  | probe {d y} : s ≠ T.root → T.par s ≠ T.root → Descent T s d y →
      Entry T s ([T.par s,s]++d) y

theorem canonical_split {s l} (h : Canonical T.par T.root s l) :
    ∃ d y u, Entry T s d y ∧ Straight T.par T.root y u ∧ l=d++u := by
  cases h with
  | straight up => exact ⟨[],_,_,.direct,up,rfl⟩
  | rear ne exc cont =>
    obtain ⟨d,y,u,down,up,eq⟩ := excursion_return (T:=T) exc cont
    exact ⟨d,y,u,.rear ne down,up,eq⟩
  | probe ne np exc cont =>
    obtain ⟨d,y,u,down,up,eq⟩ := excursion_return (T:=T) exc cont
    exact ⟨_,y,u,.probe ne np down,up,by rw [List.append_assoc,eq,List.append_assoc]⟩

theorem entry_end {s d y} (entry : Entry T s d y) (ne : s ≠ T.root) :
    (s::d).getLast? = some y ∧ y ≠ T.root := by
  have last : ∀ {v m z}, Descent T v m z → (∃ p, m=p++[z]) ∧ z ≠ T.root := by
    intro v m z h
    induction h with
    | last child => exact ⟨⟨[],rfl⟩,child.1⟩
    | more child _ ih =>
      obtain ⟨⟨p,rfl⟩,nz⟩ := ih
      exact ⟨⟨_::p,rfl⟩,nz⟩
  cases entry with
  | direct => exact ⟨rfl,ne⟩
  | rear _ h =>
    obtain ⟨⟨p,rfl⟩,nz⟩ := last h
    exact ⟨by rw [← List.cons_append,List.getLast?_concat],nz⟩
  | probe _ _ h =>
    obtain ⟨⟨p,rfl⟩,nz⟩ := last h
    rw [← List.append_assoc]
    exact ⟨by rw [← List.cons_append,List.getLast?_concat],nz⟩


open P2775Global P2775BridgeTrace

theorem straight_route {u o w t} (run : Primitive T.cutTree o u w t)
    (hy : T.valid w.robot) (ne : w.robot ≠ T.root)
    (up : Straight T.par T.root w.robot u) :
    ∃ P, ValidParks T.cutTree (ascent T w.robot) (T.dep w.robot) 0 P ∧
      (routeWords (ascent T w.robot) (T.dep w.robot) P).flatten = u := by
  have valid := Walk.valid_vertices (trace_walk run) hy
  generalize w.robot = y at *
  cases up with
  | stop => exact False.elim (ne rfl)
  | step y l h cont =>
    have dep := T.depth_step y hy h
    exact continue_parks hy cont (fun x hx => valid x (by simp [hx])) 0 (by omega) rfl rfl

#print axioms ascent_spine
#print axioms canonical_split
#print axioms straight_route

theorem up_length {path n i P} (hi : i ≤ n) (parks : ValidParks T.cutTree path n i P) :
    (upWords path n i P).length = n-i + 2*P.length := by
  induction P generalizing i with
  | nil => simp [upWords,frames,Frame.word,frameWord,beginSteps,endSteps,mainRange]
  | cons e P ih =>
    obtain ⟨r,z⟩ := e
    obtain ⟨lo,park⟩ := parks.1 (r,z) (by simp)
    have hi' : r<n := park.interior
    have low : i<r := lo
    have tail := ih (i:=r) (by omega) (parks_tail parks)
    rw [up_park,List.length_append,List.length_append,tail]
    simp [mainRange]
    omega

-- Only the entry is still represented by actual primitive moves.
-- The return uses a matching, with robot steps accounted for separately.
def EntryBudget (T : RootedTree) (w : World) (B : Nat) : Prop :=
  ∃ d q i P j, Entry T w.robot d q.robot ∧ Primitive T.cutTree i d w q ∧
    ValidParks T.cutTree (ascent T q.robot) (T.dep q.robot) 0 P ∧
    ExactRoute T.cutTree (ascent T q.robot) (T.dep q.robot) P q.holes j ∧
    i + d.length + j + T.dep q.robot + 2*P.length ≤ B

theorem canonical_to_budget {w t o l} (hr : T.valid w.robot)
    (valid : ValidHoles T.cutTree w.holes) (free : w.holes w.robot=true)
    (ne : w.robot ≠ T.root) (run : Primitive T.cutTree o l w t) (endAt : t.robot=T.root)
    (can : Canonical T.par T.root w.robot l) {B} (bound : o+l.length ≤ B) :
    EntryBudget T w B := by
  obtain ⟨d,y,u,entry,up,rfl⟩ := canonical_split (T:=T) can
  obtain ⟨q,i,j,eq,left,right⟩ := Trace.split run
  obtain ⟨last,ny⟩ := entry_end entry ne
  have eqy : q.robot=y := Option.some.inj ((trace_last left).symm.trans last)
  subst y
  obtain ⟨hv,hq⟩ := primitive_valid_final left hr valid
  have fq := end_free left free
  obtain ⟨P,hP,words⟩ := straight_route right hv ny up
  have dep := T.depth_step q.robot hv ny
  refine ⟨d,q,i,P,j,entry,left,hP,?_,?_⟩
  · apply (rooted_route_iff (ascent_spine hv) (by omega) hP hq fq j).mp
    refine ⟨t.holes,j,?_,Nat.le_refl _⟩
    rw [words,ascent_root hv,← endAt]
    exact right
  · have len := up_length (Nat.zero_le _) hP
    change (routeWords _ _ _).flatten.length = _ at len
    rw [words] at len
    rw [List.length_append] at bound
    omega

def SolvesWithin (T : RootedTree) (w : World) (B : Nat) : Prop :=
  ∃ t o l, t.robot=T.root ∧ Primitive T.cutTree o l w t ∧ o+l.length ≤ B

theorem budget_to_run {w : World} (hr : T.valid w.robot)
    (valid : ValidHoles T.cutTree w.holes) (free : w.holes w.robot=true)
    (ne : w.robot ≠ T.root) {B} (cert : EntryBudget T w B) : SolvesWithin T w B := by
  obtain ⟨d,q,i,P,j,entry,left,hP,matchCost,bound⟩ := cert
  have ny := (entry_end entry ne).2
  obtain ⟨hv,hq⟩ := primitive_valid_final left hr valid
  have fq := end_free left free
  have dep := T.depth_step q.robot hv ny
  obtain ⟨b,k,right,hk⟩ :=
    (rooted_route_iff (ascent_spine hv) (by omega) hP hq fq j).mpr matchCost
  have run := Trace.append left right
  refine ⟨_,_,_,ascent_root hv,run,?_⟩
  have len := up_length (Nat.zero_le _) hP
  change (routeWords _ _ _).flatten.length = _ at len
  rw [List.length_append,len]
  omega

-- Includes the zero-step case and arbitrary (not necessarily optimal) witnesses.
theorem global_budget_iff {w : World} (hr : T.valid w.robot)
    (valid : ValidHoles T.cutTree w.holes) (free : w.holes w.robot=true) (B : Nat) :
    SolvesWithin T w B ↔ w.robot=T.root ∨ (w.robot ≠ T.root ∧ EntryBudget T w B) := by
  constructor
  · rintro ⟨t,o,l,ht,run,bound⟩
    by_cases ne : w.robot=T.root
    · exact .inl ne
    obtain ⟨z,k,m,hz,best,opt,can⟩ :=
      canonical_optimum_exists T w hr valid free ⟨t,o,l,ht,run⟩
    exact .inr ⟨ne,canonical_to_budget hr valid free ne best hz can
      (Nat.le_trans (opt t o l ht run).1 bound)⟩
  · rintro (eq|⟨ne,cert⟩)
    · exact ⟨w,0,[],eq,.nil _,Nat.zero_le _⟩
    · exact budget_to_run hr valid free ne cert

#print axioms continue_parks
#print axioms up_length
#print axioms canonical_to_budget
#print axioms budget_to_run
#print axioms global_budget_iff
end P2775Temporal

