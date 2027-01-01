import AFStableRadix
namespace P2775Temporal.AFBridge

def radixLex {α : Type} (primary secondary : α→Int) (xs : List α) :=
  radixActual primary (radixActual secondary xs)

theorem radix_lex_member {α : Type} (p s : α→Int) (xs : List α) (x : α) :
    x∈radixLex p s xs ↔ x∈xs := by
  unfold radixLex
  rw [radix_actual_exact,stable_radix_member,radix_actual_exact,stable_radix_member]

theorem radix_lex_length {α : Type} (p s : α→Int) (xs : List α) :
    (radixLex p s xs).length=xs.length := by
  unfold radixLex
  rw [radix_actual_exact,stable_radix_length,radix_actual_exact,stable_radix_length]

theorem radix_lex_sorted {α : Type} (p s : α→Int) (xs : List α) :
    (radixLex p s xs).Pairwise (fun a b=>p a<p b ∨ p a=p b ∧ s a≤s b) := by
  unfold radixLex
  rw [radix_actual_exact,radix_actual_exact]
  let ys:=stableRadix s xs
  have sec:=stable_radix_sorted s xs
  change (stableRadix p ys).Pairwise _
  rw [List.pairwise_iff_getElem]
  intro i j hi hj ij
  let x:=(stableRadix p ys)[i]
  let y:=(stableRadix p ys)[j]
  obtain ⟨a,ah,ax,ae⟩:=stable_radix_source p ys i x (List.getElem?_eq_getElem hi)
  obtain ⟨b,bh,bx,be⟩:=stable_radix_source p ys j y (List.getElem?_eq_getElem hj)
  have ord:=List.pairwise_iff_getElem.mp (stable_radix_sorted p ys) i j hi hj ij
  change p x<p y ∨ p x=p y ∧ s x≤s y
  change p x≤p y at ord
  by_cases eq:p x=p y
  · have ab: a<b := (stable_radix_same_order p ys a b x y ax bx eq).mp (by omega)
    have e:=List.pairwise_iff_getElem.mp sec a b ah bh ab
    rw [List.getElem?_eq_getElem ah] at ax
    rw [List.getElem?_eq_getElem bh] at bx
    have ex:=Option.some.inj ax
    have ey:=Option.some.inj bx
    change s ys[a]≤s ys[b] at e
    rw [ex,ey] at e
    exact Or.inr ⟨eq,e⟩
  · exact Or.inl (by omega)

structure CurveRecord where
  fixed : Nat
  tag : Nat
  shift : Int
  base : Int
  priority : Int
deriving DecidableEq, Repr

def CurveRecord.code (x : CurveRecord) : Int := 9*(x.fixed:Int)+x.tag

def sortedCurves (xs : List CurveRecord) := radixLex CurveRecord.code CurveRecord.shift xs

def CurveLex (a b : CurveRecord) : Prop :=
  a.code<b.code ∨ a.code=b.code ∧ a.shift≤b.shift

structure CurveRun where
  first : CurveRecord
  rest : List CurveRecord
deriving DecidableEq, Repr

def CurveRun.items (g : CurveRun) := g.first::g.rest

def CurveRun.last (g : CurveRun) := g.rest.getLast?.getD g.first

def CurveRun.key (g : CurveRun) := g.first.code

def groupRuns : Nat→List CurveRecord→List CurveRun
  | 0,_=>[]
  | _+1,[]=>[]
  | f+1,x::xs=>
    let p:=fun y=>decide (y.code=x.code)
    ⟨x,xs.takeWhile p⟩::groupRuns f (xs.dropWhile p)

theorem takewhile_pred {α : Type} (p : α→Bool) (xs : List α) : ∀ x∈xs.takeWhile p,p x=true := by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    simp only [List.takeWhile_cons]
    split
    · intro x m
      rcases List.mem_cons.mp m with rfl|m
      · assumption
      · exact ih x m
    · simp

theorem dropwhile_head_false {α : Type} (p : α→Bool) (xs : List α) (x : α)
    (h : (xs.dropWhile p).head?=some x) : p x=false := by
  induction xs with
  | nil=>simp at h
  | cons a xs ih =>
    simp only [List.dropWhile_cons] at h
    split at h
    · exact ih h
    · rename_i e
      simp at h
      simpa [h] using e

theorem curve_run_last_mem (r : CurveRun) : r.last∈r.items := by
  unfold CurveRun.last CurveRun.items
  cases e:r.rest.getLast? with
  | none=>simp
  | some a=>exact List.mem_cons_of_mem _ (getlast_mem r.rest a e)

structure GroupRunsSpec (xs : List CurveRecord) (gs : List CurveRun) : Prop where
  covers : gs.flatMap CurveRun.items=xs
  keys : ∀ g∈gs,∀ x∈g.items,x.code=g.key
  order : gs.Pairwise (fun a b=>a.key<b.key)
  shifts : ∀ g∈gs,g.first.shift≤g.last.shift ∧ g.items.Pairwise (fun a b=>a.shift≤b.shift)

theorem group_runs_exact (xs : List CurveRecord) (fuel : Nat)
    (enough:xs.length≤fuel) (sorted : xs.Pairwise CurveLex) :
    GroupRunsSpec xs (groupRuns fuel xs) := by
  induction fuel generalizing xs with
  | zero=>
    have e:xs=[] := by cases xs <;> simp_all
    subst xs
    constructor <;> simp [groupRuns]
  | succ fuel ih=>
    cases xs with
    | nil=>constructor <;> simp [groupRuns]
    | cons x xs=>
      let p:=fun y : CurveRecord=>decide (y.code=x.code)
      let a:=xs.takeWhile p
      let b:=xs.dropWhile p
      let g:CurveRun:=⟨x,a⟩
      have ab:a++b=xs := List.takeWhile_append_dropWhile
      have bl:b.length≤xs.length := (List.dropWhile_sublist (l:=xs) p).length_le
      have enough':b.length≤fuel := by simp at enough; omega
      obtain ⟨head,tail⟩:=List.pairwise_cons.mp sorted
      have bsort:b.Pairwise CurveLex := tail.sublist (List.dropWhile_sublist (l:=xs) p)
      let gs:=groupRuns fuel b
      have spec:GroupRunsSpec b gs := ih b enough' bsort
      have gp:∀ y∈g.items,y.code=g.key := by
        intro y m
        rcases List.mem_cons.mp m with rfl|m
        · rfl
        · have e:=takewhile_pred p xs y m
          simpa [p,g,CurveRun.key] using e
      have gt:∀ y∈b,x.code<y.code := by
        intro y ym
        have m: y∈xs := List.Sublist.subset (List.dropWhile_sublist (l:=xs) p) ym
        have le: x.code≤y.code := by
          have e:=head y m
          rcases e with e|e <;> omega
        cases bdef:b with
        | nil=>simp [bdef] at ym
        | cons z zs =>
          have hz:b.head?=some z := by simp [bdef]
          have no:=dropwhile_head_false p xs z hz
          have zn:p z=false := no
          have ne:z.code≠x.code := by simpa [p] using zn
          have zmem:z∈b := by rw [bdef]; simp
          have zm:z∈xs := List.Sublist.subset (List.dropWhile_sublist (l:=xs) p) zmem
          have zle: x.code≤z.code := by
            have e:=head z zm
            rcases e with e|e <;> omega
          rcases List.mem_cons.mp (by simpa [bdef] using ym : y∈z::zs) with rfl|m
          · omega
          · have t: (z::zs).Pairwise CurveLex := by simpa [bdef] using bsort
            have e: CurveLex z y := (List.pairwise_cons.mp t).1 y m
            rcases e with e|e <;> omega
      have gsort:g.items.Pairwise (fun a b=>a.shift≤b.shift) := by
        have sub:g.items.Sublist (x::xs) := List.Sublist.cons₂ _ (List.takeWhile_sublist (l:=xs) p)
        have pos:=sorted.sublist sub
        have pos':=List.Pairwise.imp_mem.mp pos
        apply List.Pairwise.imp_mem.mpr
        apply pos'.imp
        intro l r e lm rm
        have z:=e lm rm
        unfold CurveLex at z
        have eql:=gp l lm
        have eqr:=gp r rm
        rcases z with z|z <;> omega
      have gl:g.first.shift≤g.last.shift := by
        have m:=curve_run_last_mem g
        rcases List.mem_cons.mp m with e|m
        · rw [e]; exact Int.le_refl _
        · exact (List.pairwise_cons.mp gsort).1 _ m
      change GroupRunsSpec (x::xs) (g::gs)
      refine ⟨?_,?_,?_,?_⟩
      · rw [List.flatMap_cons,spec.covers]
        change x::(a++b)=x::xs
        rw [ab]
      · intro r m y ym
        rcases List.mem_cons.mp m with rfl|m
        · exact gp y ym
        · exact spec.keys r m y ym
      · apply List.pairwise_cons.mpr
        refine ⟨?_,spec.order⟩
        intro r m
        have fm:r.first∈b := by
          rw [←spec.covers]
          exact List.mem_flatMap.mpr ⟨r,m,by simp [CurveRun.items]⟩
        exact gt r.first fm
      · intro r m
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨gl,gsort⟩
        · exact spec.shifts r m

def actualRuns (xs : List CurveRecord) := groupRuns xs.length (sortedCurves xs)

theorem actual_runs_exact (xs : List CurveRecord) : GroupRunsSpec (sortedCurves xs) (actualRuns xs) :=
  group_runs_exact _ xs.length (by unfold sortedCurves; rw [radix_lex_length]; exact Nat.le_refl _)
    (radix_lex_sorted _ _ _)

#print axioms radix_lex_member
#print axioms radix_lex_length
#print axioms radix_lex_sorted
#print axioms takewhile_pred
#print axioms dropwhile_head_false
#print axioms curve_run_last_mem
#print axioms group_runs_exact
#print axioms actual_runs_exact

inductive BatchMode where
  | debt | extra | release
deriving DecidableEq, Repr

def makeBatchGroup (mode : BatchMode) (holes tasks B : Nat) (r : CurveRun) : BatchGroup :=
  let low : Int := match mode with
    | .debt=> -(holes:Int)
    | .extra=> (r.first.fixed:Int)+2
    | .release=>0
  let high : Int := if mode=.debt then 0 else tasks
  let A : Int := if mode=.release then max 0 ((r.first.tag:Int)-5) else 1
  ⟨r.first.fixed,r.first.tag,low,high,r.first.shift,r.last.shift,A,B⟩

def actualBatchGroups (mode : BatchMode) (holes tasks B : Nat) (xs : List CurveRecord) :=
  (actualRuns xs).map (makeBatchGroup mode holes tasks B)

def curveCap (n : Nat) (xs : List CurveRecord) :=
  ∀ x∈xs,x.fixed≤n ∧ x.tag<9

theorem run_item_source (xs : List CurveRecord) (r : CurveRun) (rm:r∈actualRuns xs)
    (x : CurveRecord) (m:x∈r.items) : x∈xs := by
  have h:=actual_runs_exact xs
  have e:x∈sortedCurves xs := by
    rw [←h.covers]
    exact List.mem_flatMap.mpr ⟨r,rm,m⟩
  exact (radix_lex_member _ _ _ _).mp e

theorem actual_group_spec (n : Nat) (xs : List CurveRecord) (cap : curveCap n xs)
    (mode : BatchMode) (holes tasks B : Nat) :
    GroupSpec n (actualBatchGroups mode holes tasks B xs) := by
  have spec:=actual_runs_exact xs
  unfold GroupSpec actualBatchGroups
  constructor
  · rw [List.pairwise_map]
    exact spec.order.imp (fun {a b} h=>by
      unfold CurveRun.key CurveRecord.code at h
      unfold BatchGroup.code makeBatchGroup
      dsimp only
      omega)
  · intro g m
    obtain ⟨r,rm,rfl⟩:=List.mem_map.mp m
    exact cap r.first (run_item_source xs r rm r.first (by simp [CurveRun.items]))

theorem actual_debt_groups (n P holes tasks B : Nat) (xs : List CurveRecord)
    (cap : curveCap n xs) (hn:holes≤n)
    (narrow : ∀ x∈xs,P+2<x.fixed→-(P:Int)-2≤x.shift) :
    ∀ a∈actualBatchGroups .debt holes tasks B xs,
      a.high-a.low≤(n : Int) ∧ a.high≤0 ∧ 1≤a.A ∧
      ((P+2)<a.fixed→-(P : Int)-2≤a.firstShift) := by
  intro g m
  obtain ⟨r,rm,rfl⟩:=List.mem_map.mp m
  have e:=narrow r.first (run_item_source xs r rm r.first (by simp [CurveRun.items]))
  simp [makeBatchGroup]
  omega

theorem actual_extra_groups (n J holes tasks : Nat) (xs : List CurveRecord)
    (cap : curveCap n xs)
    (narrow : ∀ x∈xs,x.shift≤(x.fixed:Int)+1) :
    ∀ a∈actualBatchGroups .extra holes tasks J xs,
      (a.fixed : Int)+2≤a.low ∧ a.lastShift≤(a.fixed : Int)+1 ∧ a.B=(J : Int) := by
  intro g m
  obtain ⟨r,rm,rfl⟩:=List.mem_map.mp m
  have e:=narrow r.last (run_item_source xs r rm r.last (curve_run_last_mem r))
  have spec:=actual_runs_exact xs
  have eq:=spec.keys r rm r.last (curve_run_last_mem r)
  have c1:=cap r.first (run_item_source xs r rm r.first (by simp [CurveRun.items]))
  have c2:=cap r.last (run_item_source xs r rm r.last (curve_run_last_mem r))
  unfold CurveRun.key CurveRecord.code at eq
  simp [makeBatchGroup]
  omega

theorem actual_release_groups (n P rLen holes tasks : Nat) (xs : List CurveRecord)
    (cap : curveCap n xs) (tn:tasks≤n)
    (narrow : ∀ x∈xs,P+rLen<x.fixed→x.shift+rLen≤(P:Int)+2*rLen) :
    ∀ a∈actualBatchGroups .release holes tasks rLen xs,
      a.high-a.low≤(n : Int) ∧ 0≤a.low ∧ a.B=(rLen : Int) ∧
      (P+rLen<a.fixed→a.lastShift+rLen≤(P : Int)+2*rLen) := by
  intro g m
  obtain ⟨r,rm,rfl⟩:=List.mem_map.mp m
  have e:=narrow r.last (run_item_source xs r rm r.last (curve_run_last_mem r))
  have spec:=actual_runs_exact xs
  have eq:=spec.keys r rm r.last (curve_run_last_mem r)
  have c1:=cap r.first (run_item_source xs r rm r.first (by simp [CurveRun.items]))
  have c2:=cap r.last (run_item_source xs r rm r.last (curve_run_last_mem r))
  unfold CurveRun.key CurveRecord.code at eq
  simp [makeBatchGroup]
  omega

theorem actual_batch_rows {n P J r holes tasks : Nat} (ds es rs : List CurveRecord)
    (dc : curveCap n ds) (ec : curveCap n es) (rc : curveCap n rs)
    (hn : holes≤n) (tn : tasks≤n)
    (d : ∀ x∈ds,P+2<x.fixed→-(P:Int)-2≤x.shift)
    (e : ∀ x∈es,x.shift≤(x.fixed:Int)+1)
    (r' : ∀ x∈rs,P+J+3+r<x.fixed→x.shift+r≤(P+J+3:Int)+2*r) :
    let g : OrdinaryGroups := ⟨P,J,r,actualBatchGroups .debt holes tasks J ds,
      actualBatchGroups .extra holes tasks J es,actualBatchGroups .release holes tasks r rs⟩
    g.ok n := by
  refine ⟨actual_group_spec n ds dc _ _ _ _,actual_group_spec n es ec _ _ _ _,
    actual_group_spec n rs rc _ _ _ _,actual_debt_groups n P holes tasks J ds dc hn d,
    actual_extra_groups n J holes tasks es ec e,?_⟩
  exact actual_release_groups n (P+J+3) r holes tasks rs rc tn (by intro x m h; have a:=r' x m h; omega)

#print axioms run_item_source
#print axioms actual_group_spec
#print axioms actual_debt_groups
#print axioms actual_extra_groups
#print axioms actual_release_groups
#print axioms actual_batch_rows

open Scan

def categoryInt (a l : Int) : Nat :=
  if a≤1 then a.toNat else if l≤2 then (2+l).toNat else 5

theorem category_cap (a l : Int) (ha:0≤a) (hl:0≤l) :
    categoryInt a l<9 := by
  unfold categoryInt
  split
  · omega
  · split <;> omega

def stationPairs : List (Int×Int) := [(0,0),(0,1),(1,0),(1,1),(1,2)]

theorem station_pair_valid (z y : Int) (m : (z,y)∈stationPairs) :
    (z=0∨z=1) ∧ 0≤y ∧ y≤1+z := by
  simp [stationPairs] at m
  rcases m with m|m|m|m|m <;> omega

def stationA (v : Label) (z : Int) := v.v.a-min v.v.a (1+z)+z*v.v.l
def stationL (v : Label) (z y : Int) := (1-z)*v.v.l+y
def stationK (v : Label) (z y : Int) := stationA v z+stationL v z y
def stationR (v : Label) (h0 z : Int) := v.v.b+1+z-min v.v.a (1+z)-h0
def stationInc (v : Label) (z : Int) : Int := if z=1 ∧ 2≤v.v.a then 1 else 0
def stationFee (v : Label) (z y : Int) := v.c+3*z+(if y=2 then 1 else 0)

theorem station_fields (v : Label) (h0 z y : Int)
    (valid : Valid v.v) (h : 0≤h0 ∧ h0≤1) (mem : (z,y)∈stationPairs) :
    0≤stationA v z ∧ 0≤stationL v z y ∧
    stationK v z y=key v.v-min v.v.a (1+z)+y ∧
    -1≤stationR v h0 z ∧ stationR v h0 z≤v.v.b+2 ∧
    0≤stationInc v z ∧ stationInc v z≤1 := by
  obtain ⟨a,l,b⟩:=valid
  obtain ⟨hz,yl,yh⟩:=station_pair_valid z y mem
  rcases hz with rfl|rfl <;> simp [stationA,stationL,stationK,stationR,key,stationInc,Int.min_def] <;>
    repeat' first | split | omega

def stationDebtOne (v : Label) (h0 z y : Int) (J holes tasks : Nat) : Option CurveRecord :=
  let A:=stationA v z
  let L:=stationL v z y
  let K:=A+L
  let R:=stationR v h0 z
  let x:=min v.v.a (1+z)
  let fee:=stationFee v z y-2*(if z=1 ∧ x<2 then 1 else 0)
  if 7<J ∧ 1≤R ∧ R-J≤(holes:Int) ∧ K≤(tasks:Int) then
    some ⟨K.toNat,categoryInt A L,-R,fee,A⟩
  else none

def stationExtraOne (v : Label) (h0 z y : Int) (J tasks : Nat) : Option CurveRecord :=
  let L:=stationL v z y
  let inc:=stationInc v z
  let K:=stationK v z y+inc
  let R:=stationR v h0 z+inc
  let x:=if inc=1 then 1 else min v.v.a (1+z)
  let fee:=stationFee v z y-2*(if z=1 ∧ x<2 then 1 else 0)
  if 7<J ∧ R+2≤(J:Int) ∧ K+2≤(tasks:Int) then
    some ⟨K.toNat,(min 5 (2+L)).toNat,K-R,fee,-L⟩
  else none

def stationDebtCurves (fs : List Label) (h0 : Int) (J holes tasks : Nat) :=
  fs.flatMap fun v=>stationPairs.filterMap fun (z,y)=>stationDebtOne v h0 z y J holes tasks

def stationExtraCurves (fs : List Label) (h0 : Int) (J tasks : Nat) :=
  fs.flatMap fun v=>stationPairs.filterMap fun (z,y)=>stationExtraOne v h0 z y J tasks

theorem station_debt_one_facts (v : Label) (h0 z y : Int) (J holes tasks n P : Nat)
    (valid : Valid v.v) (bcap : v.v.b≤(n:Int)) (kcap : key v.v≤(n:Int))
    (band : key v.v≤(P:Int) ∨ v.v.b≤(P:Int)) (h : 0≤h0 ∧ h0≤1)
    (mem : (z,y)∈stationPairs) (tn:tasks≤n) (c : CurveRecord)
    (out : stationDebtOne v h0 z y J holes tasks=some c) :
    c.fixed≤n ∧ c.tag<9 ∧ -(n:Int)-2≤c.shift ∧ c.shift≤0 ∧
      (P+2<c.fixed→-(P:Int)-2≤c.shift) := by
  have f:=station_fields v h0 z y valid h mem
  unfold stationDebtOne at out
  dsimp only at out
  split at out
  · rename_i cond
    have eq:=Option.some.inj out
    rw [←eq]
    dsimp only
    refine ⟨by omega,category_cap _ _ f.1 f.2.1,by omega,by omega,?_⟩
    intro hc
    have tz:=station_pair_valid z y mem
    have e:=debt_curve_shift (P:Int) v.v.a v.v.l v.v.b (1+z) (min v.v.a (1+z)) y h0
      (stationK v z y) (stationR v h0 z)
      (by omega) (by have a:=valid.1; simp [Int.min_def]; split <;> omega)
      ⟨tz.2.1,tz.2.2⟩ h (by simpa [key] using band)
      (by simpa [key] using f.2.2.1) (by unfold stationR; omega)
      (by unfold stationK; omega)
    exact e
  · contradiction

theorem station_extra_one_facts (v : Label) (h0 z y : Int) (J tasks n : Nat)
    (valid : Valid v.v) (bcap : v.v.b≤(n:Int)) (kcap : key v.v≤(n:Int))
    (h : 0≤h0 ∧ h0≤1) (mem : (z,y)∈stationPairs) (tn:tasks≤n) (c : CurveRecord)
    (out : stationExtraOne v h0 z y J tasks=some c) :
    c.fixed≤n ∧ c.tag<9 ∧ -(n:Int)-3≤c.shift ∧ c.shift≤(c.fixed:Int)+1 := by
  have f:=station_fields v h0 z y valid h mem
  unfold stationExtraOne at out
  dsimp only at out
  split at out
  · rename_i cond
    have eq:=Option.some.inj out
    rw [←eq]
    dsimp only
    have kn : 0≤stationK v z y+stationInc v z := by unfold stationK; omega
    have t:=Int.toNat_of_nonneg kn
    have m:=Int.min_le_left 5 (2+stationL v z y)
    omega
  · contradiction

theorem station_debt_curves_facts (fs : List Label) (h0 : Int) (J holes tasks n P : Nat)
    (all : statesBound n P fs) (hb : 0≤h0 ∧ h0≤1) (tn:tasks≤n) :
    ∀ c∈stationDebtCurves fs h0 J holes tasks,
      c.fixed≤n ∧ c.tag<9 ∧ -(n:Int)-2≤c.shift ∧ c.shift≤0 ∧
      (P+2<c.fixed→-(P:Int)-2≤c.shift) := by
  intro c m
  obtain ⟨v,vm,cm⟩:=List.mem_flatMap.mp m
  obtain ⟨pair,pm,eq⟩:=List.mem_filterMap.mp cm
  rcases pair with ⟨z,y⟩
  exact station_debt_one_facts v h0 z y J holes tasks n P (all.2.1 v vm)
    (all.2.2.1 v vm).2 (all.2.2.1 v vm).1 (all.2.2.2 v vm) hb pm tn c eq

theorem station_extra_curves_facts (fs : List Label) (h0 : Int) (J tasks n P : Nat)
    (all : statesBound n P fs) (hb : 0≤h0 ∧ h0≤1) (tn:tasks≤n) :
    ∀ c∈stationExtraCurves fs h0 J tasks,
      c.fixed≤n ∧ c.tag<9 ∧ -(n:Int)-3≤c.shift ∧ c.shift≤(c.fixed:Int)+1 := by
  intro c m
  obtain ⟨v,vm,cm⟩:=List.mem_flatMap.mp m
  obtain ⟨pair,pm,eq⟩:=List.mem_filterMap.mp cm
  rcases pair with ⟨z,y⟩
  exact station_extra_one_facts v h0 z y J tasks n (all.2.1 v vm)
    (all.2.2.1 v vm).2 (all.2.2.1 v vm).1 hb pm tn c eq

theorem station_curve_count (fs : List Label) (h0 : Int) (J holes tasks : Nat) :
    (stationDebtCurves fs h0 J holes tasks).length+
      (stationExtraCurves fs h0 J tasks).length≤10*fs.length := by
  have side (f : Label→(Int×Int)→Option CurveRecord) :
      (fs.flatMap fun v=>stationPairs.filterMap (f v)).length≤5*fs.length := by
    rw [List.length_flatMap]
    have e:=map_sum_mono fs (fun v=>(stationPairs.filterMap (f v)).length) (fun _=>5) (fun v _=>by
      have h:=List.length_filterMap_le (f v) stationPairs
      exact h)
    rw [sum_const] at e
    exact e
  have d:=side (fun v (z,y)=>stationDebtOne v h0 z y J holes tasks)
  have e:=side (fun v (z,y)=>stationExtraOne v h0 z y J tasks)
  unfold stationDebtCurves stationExtraCurves
  omega

#print axioms category_cap
#print axioms station_pair_valid
#print axioms station_fields
#print axioms station_debt_one_facts
#print axioms station_extra_one_facts
#print axioms station_debt_curves_facts
#print axioms station_extra_curves_facts
#print axioms station_curve_count

def inputCap (n P : Nat) (fs : List Label) :=
  (∀ v∈fs,Valid v.v) ∧
  (∀ v∈fs,key v.v≤(n:Int) ∧ v.v.b≤(n:Int)) ∧
  (∀ v∈fs,key v.v≤(P:Int) ∨ v.v.b≤(P:Int))

def stationExactOne (v : Label) (h0 z y m : Int) (J holes tasks : Nat)
    (pref : Int→Int) : Option Label :=
  if m<0 ∨ (J:Int)<m then none else
    let N:=1+z
    let L:=stationL v z y
    let x:=min v.v.a (N-(if z=1 ∧ m≠0 ∧ v.v.b<h0+m then 1 else 0))
    let B:=v.v.b+N-x-h0-m
    let A:=v.v.a-x+z*v.v.l+max 0 (-B)
    let debt:=max B 0
    let fee:=stationFee v z y+pref m-2*(if z=1 ∧ m≠0 ∧ x<2 then 1 else 0)+A+L+debt
    if A+L≤(tasks:Int) ∧ debt≤(holes:Int) then some ⟨⟨A,L,debt⟩,fee⟩ else none

def stationExactRequests (v : Label) (h0 z : Int) (J : Nat) : List Int :=
  if J≤7 then (List.range (J+1)).map Int.ofNat else
    let inc:=stationInc v z
    let R:=stationR v h0 z+inc
    [0]++(if inc=1 ∧ 1≤R then [R] else [])++(if 0≤R then [R+1] else [])

def stationDirectLabels (fs : List Label) (h0 : Int) (J holes tasks : Nat) (pref : Int→Int) :=
  fs.flatMap fun v=>stationPairs.flatMap fun (z,y)=>
     (stationExactRequests v h0 z J).filterMap fun m=>stationExactOne v h0 z y m J holes tasks pref

theorem station_exact_request_length (v : Label) (h0 z : Int) (J : Nat) :
    (stationExactRequests v h0 z J).length≤8 := by
  unfold stationExactRequests
  split
  · simp; omega
  · dsimp only; split <;> split <;> simp

theorem station_direct_count (fs : List Label) (h0 : Int) (J holes tasks : Nat) (pref : Int→Int) :
    (stationDirectLabels fs h0 J holes tasks pref).length≤40*fs.length := by
  unfold stationDirectLabels
  rw [List.length_flatMap]
  have e:=map_sum_mono fs (fun v=> (stationPairs.flatMap fun (z,y)=>
      (stationExactRequests v h0 z J).filterMap fun m=>stationExactOne v h0 z y m J holes tasks pref).length)
    (fun _=>40) (fun v _=>by
      dsimp only
      rw [List.length_flatMap]
      have q:=map_sum_mono stationPairs (fun (z,y)=>
        ((stationExactRequests v h0 z J).filterMap fun m=>stationExactOne v h0 z y m J holes tasks pref).length)
        (fun _=>8) (fun p _=>by
          rcases p with ⟨z,y⟩
          exact Nat.le_trans (List.length_filterMap_le _ _) (station_exact_request_length v h0 z J))
      rw [sum_const] at q
      exact q)
  rw [sum_const] at e
  exact e

def outputGood (n P : Nat) (v : Label) :=
  Valid v.v ∧ key v.v≤(n:Int) ∧ v.v.b≤(n:Int) ∧
    (key v.v≤(P:Int) ∨ v.v.b≤(P:Int))

theorem station_exact_one_good (v : Label) (h0 z y m : Int) (J holes tasks n P : Nat)
    (pref : Int→Int) (valid : Valid v.v) (band : key v.v≤(P:Int) ∨ v.v.b≤(P:Int))
    (h : 0≤h0 ∧ h0≤1) (mem : (z,y)∈stationPairs) (tn:tasks≤n) (hn:holes≤n)
    (u : Label) (e : stationExactOne v h0 z y m J holes tasks pref=some u) :
    outputGood n (P+J+3) u := by
  obtain ⟨a,l,b⟩:=valid
  obtain ⟨hz,yl,yh⟩:=station_pair_valid z y mem
  unfold stationExactOne at e
  by_cases ok:m<0 ∨ (J:Int)<m
  · simp [ok] at e
  · rw [if_neg ok] at e
    let N:=1+z
    let L:=stationL v z y
    let X:=min v.v.a (N-(if z=1 ∧ m≠0 ∧ v.v.b<h0+m then 1 else 0))
    let B:=v.v.b+N-X-h0-m
    let A:=v.v.a-X+z*v.v.l+max 0 (-B)
    let debt:=max B 0
    let fee:=stationFee v z y+pref m-2*(if z=1 ∧ m≠0 ∧ X<2 then 1 else 0)+A+L+debt
    change (if A+L≤(tasks:Int) ∧ debt≤(holes:Int) then some ⟨⟨A,L,debt⟩,fee⟩ else none)=some u at e
    by_cases cap:A+L≤(tasks:Int) ∧ debt≤(holes:Int)
    · rw [if_pos cap] at e
      have eq:=Option.some.inj e
      rw [←eq]
      have xc:0≤X ∧ X≤v.v.a ∧ X≤N := by
        dsimp [X,N]
        simp only [Int.min_def]
        split <;> split <;> omega
      have av:0≤A := by
        unfold A
        have t:=Int.le_max_left 0 (-B)
        rcases hz with hz|hz <;> simp [hz] at * <;> omega
      have lv:0≤L := by
        dsimp [L,stationL]
        rcases hz with hz|hz <;> simp [hz] <;> omega
      have dv:0≤debt := Int.le_max_right _ _
      have wb:=ordinary_station_band P v.v.a v.v.l v.v.b X y z m N h0
        ⟨xc.1,xc.2.2⟩ ⟨yl,yh⟩ (by dsimp [N]; rcases hz with hz|hz <;> omega)
        hz (by omega) h b (by simpa [key] using band)
      change A+L≤(P:Int)+m+3 ∨ max 0 B≤(P:Int)+2 at wb
      have eqd:debt=max 0 B:=Int.max_comm _ _
      unfold outputGood Valid key
      dsimp only
      rw [←eqd] at wb
      rcases wb with wb|wb <;> omega
    · rw [if_neg cap] at e; contradiction

theorem station_direct_good (fs : List Label) (h0 : Int) (J holes tasks n P : Nat)
    (pref : Int→Int) (all : inputCap n P fs) (hb : 0≤h0 ∧ h0≤1) (tn:tasks≤n) (hn:holes≤n) :
    ∀ u∈stationDirectLabels fs h0 J holes tasks pref,outputGood n (P+J+3) u := by
  intro u m
  obtain ⟨v,vm,um⟩:=List.mem_flatMap.mp m
  obtain ⟨pair,pm,um⟩:=List.mem_flatMap.mp um
  rcases pair with ⟨z,y⟩
  obtain ⟨x,xm,e⟩:=List.mem_filterMap.mp um
  exact station_exact_one_good v h0 z y x J holes tasks n P pref (all.1 v vm) (all.2.2 v vm) hb pm tn hn u e

theorem station_debt_priority (v : Label) (h0 z y : Int) (J holes tasks : Nat)
    (valid : Valid v.v) (h : 0≤h0 ∧ h0≤1) (mem : (z,y)∈stationPairs)
    (c : CurveRecord) (out : stationDebtOne v h0 z y J holes tasks=some c) :
    0≤c.priority ∧ c.priority≤(c.fixed:Int) := by
  have f:=station_fields v h0 z y valid h mem
  unfold stationDebtOne at out
  dsimp only at out
  split at out
  · have eq:=Option.some.inj out
    rw [←eq]
    dsimp only
    omega
  · contradiction

theorem station_extra_priority (v : Label) (h0 z y : Int) (J tasks : Nat)
    (valid : Valid v.v) (h : 0≤h0 ∧ h0≤1) (mem : (z,y)∈stationPairs)
    (c : CurveRecord) (out : stationExtraOne v h0 z y J tasks=some c) :
    c.priority≤0 ∧ -c.priority≤(c.fixed:Int) := by
  have f:=station_fields v h0 z y valid h mem
  unfold stationExtraOne at out
  dsimp only at out
  split at out
  · have eq:=Option.some.inj out
    rw [←eq]
    dsimp only
    unfold stationK
    omega
  · contradiction

def curveSend (mode : BatchMode) (pref : Int→Int) (c : CurveRecord) (x : Int) : Label :=
  let m:=x-c.shift
  let cost:=c.base+pref m
  match mode with
  | .debt=>⟨⟨c.priority,(c.fixed:Int)-c.priority,-x⟩,cost+c.fixed-x⟩
  | .extra=>⟨⟨x+c.priority,-c.priority,0⟩,cost+x⟩
  | .release=>⟨⟨c.priority,x-c.priority,c.fixed⟩,cost⟩

theorem debt_send_good (n P J holes : Nat) (c : CurveRecord) (x : Int) (pref : Int→Int)
    (cap:c.fixed≤n) (pri:0≤c.priority ∧ c.priority≤(c.fixed:Int))
    (narrow:P+2<c.fixed→-(P:Int)-2≤c.shift)
    (range:-(holes:Int)≤x ∧ x≤0) (hn:holes≤n) (feas:1≤x-c.shift) :
    outputGood n (P+J+3) (curveSend .debt pref c x) := by
  unfold outputGood Valid key curveSend
  dsimp only
  refine ⟨⟨pri.1,by omega,by omega⟩,by omega,by omega,?_⟩
  by_cases small:c.fixed≤P+2
  · omega
  · have e:=narrow (by omega); omega

theorem extra_send_good (n P J tasks : Nat) (c : CurveRecord) (x : Int) (pref : Int→Int)
    (pri:c.priority≤0 ∧ -c.priority≤(c.fixed:Int))
    (range:(c.fixed:Int)+2≤x ∧ x≤(tasks:Int)) (tn:tasks≤n) :
    outputGood n (P+J+3) (curveSend .extra pref c x) := by
  unfold outputGood Valid key curveSend
  dsimp only
  omega

#print axioms station_exact_request_length
#print axioms station_direct_count
#print axioms station_exact_one_good
#print axioms station_direct_good
#print axioms station_debt_priority
#print axioms station_extra_priority
#print axioms debt_send_good
#print axioms extra_send_good

end P2775Temporal.AFBridge