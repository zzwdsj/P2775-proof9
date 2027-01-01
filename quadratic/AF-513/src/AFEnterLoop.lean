import AFInit
import FriendCppRear
namespace P2775Temporal.AFBridge
open Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

def intRange (L R : Nat) := if L≤R then List.range' L (R-L+1) else []

theorem mem_intRange {L R m : Nat} : m∈intRange L R ↔ L≤m ∧ m≤R := by
  unfold intRange
  split
  · simp [List.mem_range'_1]
    omega
  · simp
    omega

def entryLo (b : Vectors) (blocked : Nat) (fixed : Bool) :=
  let L:=max 1 (b.y0+b.gf.length-blocked-b.sizeG)
  if fixed then max L b.y0 else L

def entryHi (b : Vectors) (blocked : Nat) (fixed : Bool) :=
  let R:=min (b.y0+b.gf.length-blocked) b.sizeY
  if fixed then min R b.y0 else R

theorem mem_entryRange (b : Vectors) (blocked : Nat) (fixed : Bool) (m : Nat) :
    m∈intRange (entryLo b blocked fixed) (entryHi b blocked fixed) ↔
    1≤m ∧ m≤b.sizeY ∧ 0≤(b.y0:Int)+b.gf.length-blocked-m ∧
    (b.y0:Int)+b.gf.length-blocked-m≤b.sizeG ∧ (fixed=true→m=b.y0) := by
  rw [mem_intRange]
  cases fixed <;> simp [entryLo,entryHi] <;> omega

def makeInput (b : Vectors) (blocked : Nat) (need : Bool) (y h walk m : Nat) : ForkInput :=
  let g:=b.y0+b.gf.length-blocked-m
  ⟨need,y,h,m,g,walk+((m:Int)-b.y0).natAbs+(b.adjust m g).1⟩

def rangeScan (b : Vectors) (blocked : Nat) (fixed need : Bool) (y h walk : Nat) :=
   (intRange (entryLo b blocked fixed) (entryHi b blocked fixed)).map
     (makeInput b blocked need y h walk)

theorem range_scan_iff (b : Vectors) (blocked : Nat) (fixed need : Bool) (y h walk : Nat)
    (f : ForkInput) :
    f∈rangeScan b blocked fixed need y h walk↔
      f∈(b.mScan blocked fixed need y h walk).map Prod.snd := by
  unfold rangeScan Vectors.mScan
  simp only [List.mem_map,List.mem_flatMap,List.mem_range'_1,mem_entryRange]
  constructor
  · rintro ⟨m,⟨lo,hi,hg1,hg2,eq⟩,rfl⟩
    let p := walk+((m:Int)-b.y0).natAbs
    refine ⟨(p,makeInput b blocked need y h walk m),⟨m,⟨lo,by omega⟩,?_⟩,rfl⟩
    have g : ((b.y0:Int)+b.gf.length-blocked-m).toNat=b.y0+b.gf.length-blocked-m := by omega
    simp [hg1,hg2,makeInput,g,p]
    exact eq
  · rintro ⟨p,⟨m,hm,h⟩,rfl⟩
    split at h
    · rename_i q
      obtain rfl := List.mem_singleton.mp h
      refine ⟨m,⟨hm.1,by omega,q.1,q.2.1,q.2.2⟩,?_⟩
      have g : ((b.y0:Int)+b.gf.length-blocked-m).toNat=b.y0+b.gf.length-blocked-m := by omega
      simp [makeInput,g]
    · simp at h

#print axioms mem_entryRange
#print axioms range_scan_iff
def shallowMerged (b : Vectors) (fixed need : Bool) (y : Nat) :=
  (intRange (entryLo b 0 fixed) (entryHi b 0 fixed)).map fun m =>
    if m=b.y0 then makeInput b 0 false y 1 2 m else makeInput b 0 need y 1 4 m

theorem shallow_merge_iff (b : Vectors) (fixed need : Bool) (y : Nat) (f : ForkInput) :
   f∈shallowMerged b fixed need y ↔
   f∈rangeScan b 0 true false y 1 2 ∨
   (fixed=false ∧ f∈rangeScan b 0 false need y 1 4 ∧ f.m≠b.y0) := by
  unfold shallowMerged rangeScan
  simp only [List.mem_map,mem_entryRange]
  constructor
  · rintro ⟨m,⟨a,c,g,h,k⟩,e⟩
    by_cases hm : m=b.y0
    · left
      exact ⟨m,⟨a,c,g,h,by simp [hm]⟩,by simpa [hm] using e⟩
    · right
      have ff : fixed=false := by cases fixed <;> simp_all
      rw [if_neg hm] at e
      refine ⟨ff,⟨m,⟨a,c,g,h,by simp⟩,e⟩,?_⟩
      have p := congrArg ForkInput.m e
      exact p.symm ▸ hm
  · rintro (⟨m,⟨a,c,g,h,k⟩,e⟩|⟨ff,⟨m,⟨a,c,g,h,k⟩,e⟩,ne⟩)
    · have hm := k True.intro
      exact ⟨m,⟨a,c,g,h,fun _=>hm⟩,by simpa [hm] using e⟩
    · have p := congrArg ForkInput.m e
      have hm : m≠b.y0 := fun t=>ne (p.symm ▸ t)
      exact ⟨m,⟨a,c,g,h,by simp [ff]⟩,by simpa [hm] using e⟩

theorem shallow_merge_actual (G : Scan.Adj T) {s y : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (my : y∈G.kids s) (f : ForkInput) :
    let b := G.vectors A s y
    f∈shallowMerged b (decide (T.par s=T.root)) (!A (T.par s)) y ↔
      f∈afTickets G s A (.child y) ∨
      (T.par s≠T.root ∧ f∈afTickets G s A (.probe y)) := by
  dsimp only
  rw [shallow_merge_iff,range_scan_iff,range_scan_iff]
  have counts := (G.vector_counts A vs ns my).1
  simp [afTickets,Adj.tickets,keepChanged,counts,List.mem_filter]

#print axioms shallow_merge_iff
#print axioms shallow_merge_actual
structure AFChain where
  d : Nat
  blocked : Nat
  price : Nat
  deriving DecidableEq

def AFChain.push (A : Holes) (q : AFChain) (u : Nat) :=
  AFChain.mk (q.d+1) (q.blocked+(if A u then 0 else 1)) (q.price+q.blocked)

def afChain (A : Holes) (xs : List Nat) := xs.foldl (AFChain.push A) ⟨0,0,0⟩

theorem chain_eq_count (A : Holes) (xs : List Nat) :
    afChain A xs=⟨(countChain A xs).d,(countChain A xs).blocked,(countChain A xs).cost⟩ := by
  suffices ∀ l : List Nat, afChain A l.reverse=
      ⟨(countChain A l.reverse).d,(countChain A l.reverse).blocked,(countChain A l.reverse).cost⟩ by
    simpa using this xs.reverse
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.reverse_cons,afChain,List.foldl_append,← afChain,ih]
    simp only [countChain,List.foldl_append]
    let q:=countChain A l.reverse
    have lim := (chain_limits A l.reverse).2.2
    change q.total≤q.blocked*q.d at lim
    change ([x].foldl (AFChain.push A) ⟨q.d,q.blocked,q.cost⟩)=
      ⟨([x].foldl (ChainStats.push A) q).d,([x].foldl (ChainStats.push A) q).blocked,([x].foldl (ChainStats.push A) q).cost⟩
    cases h : A x <;> simp [AFChain.push,ChainStats.push,ChainStats.cost,h,Nat.mul_succ,Nat.succ_mul]
    all_goals omega

def deepRange (G : Scan.Adj T) (A : Holes) (l : List Nat) (u y : Nat) :=
  let q := afChain A (l++[u])
  rangeScan (G.vectors A u y) q.blocked false false y (q.d+1) (2*(q.d+1)+q.price)

theorem deep_range_actual (G : Scan.Adj T) {s : Nat} {A : Holes} {l : List Nat} {u y : Nat}
    (vs : T.valid s) (ns : s≠T.root) (seed : Seed.deep l u y∈G.seeds s) (f : ForkInput) :
    f∈deepRange G A l u y↔f∈afTickets G s A (.deep l u y) := by
  unfold deepRange
  rw [chain_eq_count]
  simp only
  rw [range_scan_iff]
  have m := (G.cover vs ns _).mp seed
  cases m with
  | @deep l u y a r d _ _ w _ =>
    have vv := P2775Tree.Walk.valid_vertices w vs
    have sub : ∀ x∈s::(l++[u]), T.valid x := by
      intro x mx
      apply vv
      simp at mx ⊢
      exact mx.imp_right (fun g => g.imp_right (fun j => Or.inl j))
    obtain ⟨b,c⟩ := chain_values A d sub
    have len := (chain_limits A (l++[u])).1
    rw [List.length_append,List.length_singleton] at len
    simp [b,c,len,afTickets,Adj.tickets,keepChanged]

#print axioms chain_eq_count
#print axioms deep_range_actual
def actualInputs (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  (if 2≤(G.kids s).length then (G.kids s).flatMap (fun y=>
      shallowMerged (G.vectors A s y) (decide (T.par s=T.root)) (!A (T.par s)) y) else []) ++
  (G.cppDeep s).flatMap (fun z=>match z with
    | .deep l u y => deepRange G A l u y
    | _ => [])

theorem cppDeep_only (G : Scan.Adj T) (s : Nat) (z : Seed) (m : z∈G.cppDeep s) :
    ∃ l u y, z=.deep l u y := by
  unfold Adj.cppDeep at m
  obtain ⟨x,h,m⟩ := List.mem_flatMap.mp m
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
  exact ⟨_,_,_,rfl⟩

theorem actual_inputs_iff (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (f : ForkInput) :
    f∈actualInputs G s A↔f∈afInputs G s A := by
  unfold actualInputs afInputs afSeeds
  rw [List.flatMap_append,List.mem_append,List.mem_append]
  have dp : ∀ z∈G.cppDeep s, z∈G.seeds s := by
    intro z m
    apply (G.cover vs ns _).mpr
    rw [G.cpp_deep vs ns] at m
    exact G.deep_sound vs ns m
  have eq : f∈(G.cppDeep s).flatMap (fun z=>match z with
    | .deep l u y=>deepRange G A l u y
    | _=>[])↔f∈(G.cppDeep s).flatMap (afTickets G s A) := by
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨z,mz,h⟩
      obtain ⟨l,u,y,rfl⟩ := cppDeep_only G s z mz
      exact ⟨_,mz,(deep_range_actual G vs ns (dp _ mz) f).mp h⟩
    · rintro ⟨z,mz,h⟩
      obtain ⟨l,u,y,rfl⟩ := cppDeep_only G s z mz
      exact ⟨_,mz,(deep_range_actual G vs ns (dp _ mz) f).mpr h⟩
  rw [eq]
  apply or_congr_left
  by_cases big : 2≤(G.kids s).length
  · rw [if_pos big,if_pos big,List.flatMap_append,List.mem_append,List.flatMap_map,List.mem_flatMap,List.mem_flatMap]
    by_cases np : T.par s≠T.root
    · rw [if_pos np,List.flatMap_map,List.mem_flatMap]
      constructor
      · rintro ⟨y,my,hh⟩
        rcases (shallow_merge_actual G (A:=A) vs ns my f).mp hh with h|⟨_,h⟩
        · exact Or.inl ⟨y,my,h⟩
        · exact Or.inr ⟨y,my,h⟩
      · rintro (⟨y,my,h⟩|⟨y,my,h⟩)
        · exact ⟨y,my,(shallow_merge_actual G (A:=A) vs ns my f).mpr (Or.inl h)⟩
        · exact ⟨y,my,(shallow_merge_actual G (A:=A) vs ns my f).mpr (Or.inr ⟨np,h⟩)⟩
    · rw [if_neg np]
      simp only [List.flatMap_nil,List.not_mem_nil,or_false]
      constructor
      · rintro ⟨y,my,hh⟩
        rcases (shallow_merge_actual G (A:=A) vs ns my f).mp hh with h|⟨no,_⟩
        · exact ⟨y,my,h⟩
        · exact False.elim (np no)
      · rintro ⟨y,my,h⟩
        exact ⟨y,my,(shallow_merge_actual G (A:=A) vs ns my f).mpr (Or.inl h)⟩
  · simp [big]

#print axioms actual_inputs_iff
def segEnd (d start lo R : Nat) :=
  if d≠0 then R else min R (if lo<start then start-1 else if lo=start then start else R)

def probeBit (d start m : Nat) : Bool := decide (d=0 ∧ m≠start)

theorem seg_valid (d start lo R : Nat) (h : lo≤R) :
    lo≤segEnd d start lo R ∧ segEnd d start lo R≤R := by
  unfold segEnd
  repeat' first | omega | split

theorem seg_probe_const (d start lo R m : Nat) (lole : lo≤m) (hi : m≤segEnd d start lo R) :
    probeBit d start m=probeBit d start lo := by
  by_cases hd : d=0
  · subst d
    by_cases before : lo<start
    · simp [segEnd,before] at hi
      have ne : m≠start := by omega
      simp [probeBit,ne,show lo≠start by omega]
    · by_cases mid : lo=start
      · simp [segEnd,before,mid] at hi
        have e : m=start := by omega
        simp [probeBit,e,mid]
      · have ne : m≠start := by omega
        simp [probeBit,ne,mid]
  · simp [probeBit,hd]

theorem seg_nondeep_step (start lo R : Nat) (_h : lo≤R) (before : lo<start)
    (notDone : segEnd 0 start lo R<R) : segEnd 0 start lo R+1=start := by
  simp [segEnd,before] at notDone ⊢
  omega

theorem seg_middle_step (start R : Nat) (h : start≤R)
    (_notDone : segEnd 0 start start R<R) : segEnd 0 start start R+1=start+1 := by
  simp [segEnd,Nat.min_eq_right h]

theorem seg_final (d start lo R : Nat) (h : d≠0 ∨ start<lo) : segEnd d start lo R=R := by
  rcases h with dh|sh
  · simp [segEnd,dh]
  · simp [segEnd,show ¬lo<start by omega,show lo≠start by omega]

theorem probe_segment_need (d start lo R m : Nat) (frontHole : Bool)
    (h : lo≤m) (k : m≤segEnd d start lo R) :
    (probeBit d start m && !frontHole)=(probeBit d start lo && !frontHole) := by
  rw [seg_probe_const d start lo R m h k]

#print axioms seg_valid
#print axioms seg_probe_const
#print axioms seg_nondeep_step
#print axioms seg_middle_step
#print axioms seg_final
#print axioms probe_segment_need
theorem range_len (L R : Nat) : (intRange L R).length≤R+1 := by
  unfold intRange
  split <;> simp <;> omega

theorem range_scan_length (b : Vectors) (blocked : Nat) (fixed need : Bool) (y h walk : Nat) :
    (rangeScan b blocked fixed need y h walk).length≤b.sizeY := by
  unfold rangeScan intRange entryLo entryHi
  simp only [List.length_map]
  cases fixed <;> simp
  all_goals repeat' first | omega | split <;> simp_all

theorem shallow_count (b : Vectors) (fixed need : Bool) (y : Nat) :
    (shallowMerged b fixed need y).length≤b.sizeY := by
  unfold shallowMerged
  have e := range_scan_length b 0 fixed need y 1 2
  simpa [rangeScan] using e

theorem deep_count (G : Scan.Adj T) (A : Holes) (l : List Nat) (u y : Nat) :
    (deepRange G A l u y).length≤(G.vectors A u y).sizeY := by
  exact range_scan_length _ _ _ _ _ _ _

theorem entry_seed_weight (j : Job T W) :
    ((afSeeds j.adj W.robot).map (Scan.Phys.weight T W.robot)).sum≤3*T.vertices.length := by
  rw [afSeeds_eq j.adj j.vs j.ns]
  exact Scan.Phys.seed_weight j

theorem sum_scaled (xs : List Nat) (k : Nat) :
    (xs.map (fun x=>k*x)).sum=k*xs.sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih,Nat.mul_add]

theorem entry_work_aggregation (j : Job T W) (K : Nat) :
    let n := T.vertices.length
    ((afSeeds j.adj W.robot).map (fun z=>K*(n+1)*Scan.Phys.weight T W.robot z)).sum≤
      3*K*(n+1)*n := by
  intro n
  have eq : ((afSeeds j.adj W.robot).map (fun z=>K*(n+1)*Scan.Phys.weight T W.robot z))=
      (((afSeeds j.adj W.robot).map (Scan.Phys.weight T W.robot)).map (fun x=>K*(n+1)*x)) := by
      rw [List.map_map]; rfl
  rw [eq,sum_scaled]
  have w := entry_seed_weight j
  have e := Nat.mul_le_mul_left (K*(n+1)) w
  simpa [n,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using e

#print axioms range_scan_length
#print axioms shallow_count
#print axioms deep_count
#print axioms entry_seed_weight
#print axioms entry_work_aggregation
end P2775Temporal.AFBridge
