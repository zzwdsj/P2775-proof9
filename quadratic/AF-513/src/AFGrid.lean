import AFEnterLoop
namespace P2775Temporal.AFBridge
open Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

structure EntryKey where
  l : Nat
  a : Nat
  b : Nat
deriving DecidableEq, Repr

structure EWrite where
  k : EntryKey
  c : Int
deriving DecidableEq, Repr

abbrev EGrid := Array (Array (Array (Option Int)))

def shape (g : EGrid) (n : Nat) : Prop :=
  g.size=n ∧
  (∀ l< n, (g[l]?.getD #[]).size=n-l) ∧
  (∀ l< n, ∀ a<n-l, ((g[l]?.getD #[])[a]?.getD #[]).size=6)

def keyValid (n : Nat) (k : EntryKey) := k.l<n ∧ k.a<n-k.l ∧ k.b<6

def newGrid (n : Nat) : EGrid :=
  Array.ofFn fun l : Fin n =>
    Array.replicate (n-l.val) (Array.replicate 6 none)

theorem new_shape (n : Nat) : shape (newGrid n) n := by
  unfold shape newGrid
  constructor
  · simp
  constructor
  · intro l h
    simp [Array.getElem?_ofFn,h]
  · intro l hl a ha
    simp [Array.getElem?_ofFn,Array.getElem?_replicate,hl,ha]

def getE (g : EGrid) (k : EntryKey) : Option Int :=
  (((g[k.l]?.getD #[])[k.a]?.getD #[])[k.b]?.getD none)

def putE (g : EGrid) (w : EWrite) : EGrid :=
  let row := g[w.k.l]?.getD #[]
  let cell := row[w.k.a]?.getD #[]
  g.setIfInBounds w.k.l (row.setIfInBounds w.k.a
    (cell.setIfInBounds w.k.b (minOpt (cell[w.k.b]?.getD none) (some w.c))))

theorem new_get (n : Nat) (k : EntryKey) : getE (newGrid n) k=none := by
  unfold getE newGrid
  by_cases hl : k.l<n
  · by_cases ha : k.a<n-k.l
    · simp [Array.getElem?_ofFn,Array.getElem?_replicate,hl,ha]; split <;> rfl
    · simp [Array.getElem?_ofFn,Array.getElem?_replicate,hl,ha]
  · simp [Array.getElem?_ofFn,hl]

theorem put_shape {g : EGrid} {n : Nat} (sh : shape g n) (w : EWrite) : shape (putE g w) n := by
  obtain ⟨gs,rs,cs⟩ := sh
  unfold shape putE
  simp only [Array.size_setIfInBounds]
  refine ⟨gs,?_,?_⟩
  · intro l hl
    rw [Array.getElem?_setIfInBounds]
    by_cases e : w.k.l=l
    · subst l
      simp only [gs,hl,↓reduceIte,Option.getD_some,Array.size_setIfInBounds]
      exact rs _ hl
    · simp [e,rs _ hl]
  · intro l hl a ha
    rw [Array.getElem?_setIfInBounds]
    by_cases e : w.k.l=l
    · subst l
      simp only [↓reduceIte,gs,hl,Option.getD_some]
      rw [Array.getElem?_setIfInBounds]
      by_cases q : w.k.a=a
      · subst a
        simp only [rs _ hl,ha,↓reduceIte,Option.getD_some,Array.size_setIfInBounds]
        exact cs _ hl _ ha
      · simp [q,cs _ hl _ ha]
    · simp [e,cs _ hl _ ha]

theorem put_get {g : EGrid} {n : Nat} (sh : shape g n)
    (w : EWrite) (k : EntryKey) (valid : keyValid n k) :
    getE (putE g w) k=if w.k=k then minOpt (getE g k) (some w.c) else getE g k := by
  obtain ⟨gs,rs,cs⟩ := sh
  obtain ⟨hl,ha,hb⟩ := valid
  unfold getE putE
  rw [Array.getElem?_setIfInBounds]
  by_cases e : w.k.l=k.l
  · simp only [e,↓reduceIte,gs,hl,Option.getD_some]
    rw [Array.getElem?_setIfInBounds]
    by_cases q : w.k.a=k.a
    · simp only [q,↓reduceIte,rs _ hl,ha,Option.getD_some]
      rw [Array.getElem?_setIfInBounds]
      by_cases r : w.k.b=k.b
      · have eq : w.k=k := by cases w with | mk wk c => cases wk; cases k; simp_all
        simp [r,eq,cs _ hl _ ha,hb]
      · have ne : w.k≠k := by intro h; exact r (congrArg EntryKey.b h)
        simp [r,ne]
    · have ne : w.k≠k := by intro h; exact q (congrArg EntryKey.a h)
      simp [q,ne]
  · have ne : w.k≠k := by intro h; exact e (congrArg EntryKey.l h)
    simp [e,ne]

def applyWrites (g : EGrid) (ws : List EWrite) := ws.foldl putE g

theorem write_shape {g : EGrid} {n : Nat} (sh : shape g n) (ws : List EWrite) :
    shape (applyWrites g ws) n := by
  induction ws generalizing g with
  | nil => exact sh
  | cons w ws ih => exact ih (put_shape sh w)

theorem write_get {g : EGrid} {n : Nat} (sh : shape g n) (ws : List EWrite)
    (k : EntryKey) (valid : keyValid n k) (B : Int) :
    AtMost (getE (applyWrites g ws) k) B ↔
      AtMost (getE g k) B ∨ ∃ w∈ws, w.k=k ∧ w.c≤B := by
  induction ws generalizing g with
  | nil => simp [applyWrites]
  | cons w ws ih =>
    change AtMost (getE (applyWrites (putE g w) ws) k) B ↔ _
    rw [ih (put_shape sh w),put_get sh w k valid]
    by_cases e : w.k=k
    · simp only [e,↓reduceIte,minOpt_le]
      simp [AtMost,or_assoc,e]
    · simp [e]

theorem grid_exact (n : Nat) (ws : List EWrite) (k : EntryKey) (valid : keyValid n k) (B : Int) :
    AtMost (getE (applyWrites (newGrid n) ws) k) B ↔
      ∃ w∈ws, w.k=k ∧ w.c≤B := by
  rw [write_get (new_shape n) ws k valid B,new_get]
  simp [AtMost]

#print axioms new_shape
#print axioms put_shape
#print axioms put_get
#print axioms write_shape
#print axioms write_get
#print axioms grid_exact
theorem zip_member {xs : List α} {x : α} {i : Nat} :
    (x,i)∈xs.zipIdx ↔ xs[i]?=some x := by
  constructor
  · intro h
    have e := List.mem_zipIdx h
    have b : i<xs.length := by omega
    have q := List.getElem?_eq_getElem (l:=xs) b
    rw [q]
    congr
    simpa using e.2.2.symm
  · intro h
    have q : (xs.zipIdx)[i]?=some (x,i) := by rw [List.getElem?_zipIdx,h]; simp
    obtain ⟨b,eq⟩ := List.getElem?_eq_some_iff.mp q
    exact List.mem_iff_getElem.mpr ⟨i,b,eq⟩

def shortRow (g : EGrid) (n a b : Nat) :=
  (List.range (n-a)).map (fun l=>getE g ⟨l,a,b+3⟩)

theorem row_length (g : EGrid) (n a b : Nat) : (shortRow g n a b).length=n-a := by
  simp [shortRow]

theorem row_get (g : EGrid) (n a b l : Nat) :
    (shortRow g n a b)[l]?=if l<n-a then some (getE g ⟨l,a,b+3⟩) else none := by
  unfold shortRow
  rw [List.getElem?_map]
  split
  · rw [List.getElem?_range (by assumption)]
    rfl
  · rw [List.getElem?_eq_none_iff.mpr (by simp; omega)]
    rfl

def colWrites (g : EGrid) (n a b : Nat) : List EWrite :=
  ((suffixScan (shortRow g n a b)).zipIdx).filterMap fun (c,l)=>
    c.map (fun v=>⟨⟨l,a,b⟩,v+(l*(l+1)/2:Nat)⟩)

theorem col_length (g : EGrid) (n a b : Nat) :
    (colWrites g n a b).length≤n-a := by
  unfold colWrites
  exact Nat.le_trans (List.length_filterMap_le _ _) (by rw [List.length_zipIdx,scan_length,row_length]; exact Nat.le_refl _)

theorem col_member (g : EGrid) (n a b : Nat) (w : EWrite) :
    w∈colWrites g n a b ↔
      w.k.a=a ∧ w.k.b=b ∧ w.k.l<n-a ∧ shortCell (shortRow g n a b) w.k.l=some w.c := by
  unfold colWrites
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨c,l⟩,mem,eq⟩
    have h := List.mem_zipIdx mem
    have k : l<(suffixScan (shortRow g n a b)).length := by omega
    cases c with
    | none => simp at eq
    | some v =>
      change some (EWrite.mk ⟨l,a,b⟩ (v+(l*(l+1)/2:Nat)))=some w at eq
      injection eq with eq
      subst w
      refine ⟨rfl,rfl,by rw [scan_length,row_length] at k; exact k,?_⟩
      unfold shortCell
      have z := zip_member.mp mem
      rw [z]
      rfl
  · rintro ⟨ea,eb,el,ev⟩
    unfold shortCell at ev
    have k : w.k.l<(suffixScan (shortRow g n a b)).length := by rw [scan_length,row_length]; exact el
    cases h : (suffixScan (shortRow g n a b))[w.k.l]?.getD none with
    | none => simp [h] at ev
    | some v =>
      have z : (suffixScan (shortRow g n a b))[w.k.l]?=some (some v) := by
        rw [List.getElem?_eq_getElem k] at h ⊢
        simp_all
      refine ⟨(some v,w.k.l),zip_member.mpr z,?_⟩
      simp only [h,Option.map_some,Option.some.injEq] at ev
      change some (EWrite.mk ⟨w.k.l,a,b⟩ (v+(w.k.l*(w.k.l+1)/2:Nat)))=some w
      congr 1
      cases w with
      | mk wk c => cases wk; simp_all

def finishWrites (g : EGrid) (n : Nat) : List EWrite :=
  (List.range n).flatMap fun a=>
    (List.range 3).flatMap fun b=>colWrites g n a b

def finishGrid (g : EGrid) (n : Nat) := applyWrites g (finishWrites g n)

theorem finish_shape {g : EGrid} {n : Nat} (h : shape g n) :
    shape (finishGrid g n) n := write_shape h _

theorem finish_member (g : EGrid) (n : Nat) (w : EWrite) :
    w∈finishWrites g n ↔ w.k.a<n ∧ w.k.b<3 ∧ w.k.l<n-w.k.a ∧
      shortCell (shortRow g n w.k.a w.k.b) w.k.l=some w.c := by
  unfold finishWrites
  simp only [List.mem_flatMap,List.mem_range,col_member]
  constructor
  · rintro ⟨a,an,b,bn,ea,eb,el,ev⟩
    simpa [ea,eb] using And.intro an (And.intro bn (And.intro el ev))
  · rintro ⟨an,bn,el,ev⟩
    exact ⟨w.k.a,an,w.k.b,bn,rfl,rfl,el,ev⟩

theorem finish_get {g : EGrid} {n : Nat} (sh : shape g n)
    (k : EntryKey) (valid : keyValid n k) (hb : k.b<3) (B : Int) :
    AtMost (getE (finishGrid g n) k) B ↔
      AtMost (getE g k) B ∨ AtMost (shortCell (shortRow g n k.a k.b) k.l) B := by
  unfold finishGrid
  rw [write_get sh _ k valid B]
  constructor
  · rintro (h|⟨w,m,e,h⟩)
    · exact Or.inl h
    · have q := (finish_member g n w).mp m
      exact Or.inr ⟨w.c,by simpa [e] using q.2.2.2,h⟩
  · rintro (h|⟨c,e,h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨⟨k,c⟩,?_,rfl,h⟩
      apply (finish_member g n ⟨k,c⟩).mpr
      obtain ⟨hl,ha,bb⟩ := valid
      change k.a<n ∧ k.b<3 ∧ k.l<n-k.a ∧ _
      exact ⟨by omega,hb,by omega,e⟩

#print axioms zip_member
#print axioms row_get
#print axioms col_length
#print axioms col_member
#print axioms finish_shape
#print axioms finish_member
#print axioms finish_get
open Pay

def allPay : List Pay := [NONE,G,S,Y,F]

theorem pay_mem (p : Pay) : p∈allPay := by cases p <;> decide

def decideAllowed (G : Scan.Adj T) (A : Holes) (s : Nat) (f : ForkInput) (r z : Pay) :
    Decidable (afAllowed G A s f r z) := by
  unfold afAllowed
  infer_instance

def decideFits (v : Bins) (k : Counts) : Decidable (v.fits k) := by
  unfold Bins.fits
  infer_instance

def directWrites (T : RootedTree) (s : Nat) (A : Holes) : List EWrite :=
  (List.range ((rearPoints T s A).length+1)).map fun l=>⟨⟨l,0,0⟩,DirectCodePrice T s A l⟩

def shortOfFork (G : Scan.Adj T) (s : Nat) (A : Holes) (f : ForkInput) (r z : Pay) : List EWrite :=
  let v := afPrepared G A s f
  let q := probeFlag f.need (payFront r z)
  if @ite _ (afAllowed G A s f r z) (decideAllowed G A s f r z) true false &&
    @ite _ (v.fits (payCounts r z)) (decideFits v (payCounts r z)) true false
  then
    (List.range ((codeImmediate v f.h r z).length+1)).map fun i=>
      ⟨⟨lockLen f.h r z,i+q,payFront r z+q+3⟩,codeBase v f.h f.base r z i⟩
  else []

def shortWrites (G : Scan.Adj T) (s : Nat) (A : Holes) : List EWrite :=
  (actualInputs G s A).flatMap fun f=>
    allPay.flatMap fun r=>allPay.flatMap fun z=>shortOfFork G s A f r z

theorem directWrite_exact (T : RootedTree) (s : Nat) (A : Holes) (w : EWrite) :
    w∈directWrites T s A ↔ w.k.a=0 ∧ w.k.b=0 ∧ w.k.l≤(rearPoints T s A).length ∧
      w.c=DirectCodePrice T s A w.k.l := by
  unfold directWrites
  rw [List.mem_map]
  constructor
  · rintro ⟨l,m,rfl⟩
    simp only [List.mem_range] at m
    exact ⟨rfl,rfl,by change l≤_; omega,rfl⟩
  · rintro ⟨ea,eb,el,ec⟩
    refine ⟨w.k.l,List.mem_range.mpr (by omega),?_⟩
    cases w with
    | mk k c => cases k; simp_all

theorem shortOfFork_exact (G : Scan.Adj T) (s : Nat) (A : Holes) (f : ForkInput) (r z : Pay) (w : EWrite) :
    w∈shortOfFork G s A f r z ↔
    afAllowed G A s f r z ∧
    let v := afPrepared G A s f
    let q := probeFlag f.need (payFront r z)
    v.fits (payCounts r z) ∧ ∃ i≤(codeImmediate v f.h r z).length,
      w.k.l=lockLen f.h r z ∧ w.k.a=i+q ∧ w.k.b=payFront r z+q+3 ∧
      w.c=codeBase v f.h f.base r z i := by
  unfold shortOfFork
  dsimp only
  by_cases h : afAllowed G A s f r z
  · by_cases j : (afPrepared G A s f).fits (payCounts r z)
    · simp only [h,j,ite_true,Bool.and_self,if_true,true_and,List.mem_map,List.mem_range]
      constructor
      · rintro ⟨i,m,rfl⟩
        exact ⟨i,by omega,rfl,rfl,rfl,rfl⟩
      · rintro ⟨i,m,el,ea,eb,ec⟩
        refine ⟨i,by omega,?_⟩
        cases w with
        | mk k c => cases k; simp_all
    · simp [h,j]
  · simp [h]

theorem shortWrite_exact (G : Scan.Adj T) {s : Nat} {A : Holes} (vs : T.valid s) (ns : s≠T.root)
    (L a b : Nat) (c : Int) :
    EWrite.mk ⟨L,a,b+3⟩ c∈shortWrites G s A ↔ ShortSource G s A L a b c := by
  unfold shortWrites ShortSource
  simp only [List.mem_flatMap,shortOfFork_exact,actual_inputs_iff G vs ns,pay_mem,true_and]
  constructor
  · rintro ⟨f,m,r,z,h,k,i,ic,le,ae,be,ce⟩
    exact ⟨f,m,r,z,i,h,k,ic,le,ae,by omega,ce⟩
  · rintro ⟨f,m,r,z,i,h,k,ic,le,ae,be,ce⟩
    exact ⟨f,m,r,z,h,k,i,ic,le,ae,by omega,ce⟩

#print axioms directWrite_exact
#print axioms shortOfFork_exact
#print axioms shortWrite_exact
def longOfFork (G : Scan.Adj T) (s : Nat) (A : Holes) (f : ForkInput) : List EWrite :=
  let v := afPrepared G A s f
  let q := probeFlag f.need 0
  (List.range ((codeLockedTail v f.h NONE NONE).length)).flatMap fun j0=>
    let j := j0+1
    (List.range ((codeImmediate v f.h NONE NONE).length+1)).map fun i=>
      ⟨⟨lockLen f.h NONE NONE+j,i+q,q⟩,
        codeBase v f.h f.base NONE NONE i+
        (lockLen f.h NONE NONE*(lockLen f.h NONE NONE+1)/2:Nat)+j+
        bill (codeLockedTail v f.h NONE NONE) j⟩

-- Specification enumeration. The actual AF writes one minimizer per (segment,v,i);
-- it must not run this cubic all-forks loop. Its local minimum equivalence
-- is established by curve_scan_exact / curve_scan_price_le in AFEntryMin.
def specLongWrites (G : Scan.Adj T) (s : Nat) (A : Holes) : List EWrite :=
  (actualInputs G s A).flatMap (longOfFork G s A)

theorem longOfFork_exact (G : Scan.Adj T) (s : Nat) (A : Holes) (f : ForkInput) (w : EWrite) :
    w∈longOfFork G s A f ↔
    ∃ i j, 0<j ∧
      let v := afPrepared G A s f
      let q := probeFlag f.need 0
      i≤(codeImmediate v f.h NONE NONE).length ∧
      j≤(codeLockedTail v f.h NONE NONE).length ∧
      w.k.a=i+q ∧ w.k.l=lockLen f.h NONE NONE+j ∧ w.k.b=q ∧
      w.c=codeBase v f.h f.base NONE NONE i+
      (lockLen f.h NONE NONE*(lockLen f.h NONE NONE+1)/2:Nat)+j+
      bill (codeLockedTail v f.h NONE NONE) j := by
  unfold longOfFork
  simp only [List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨j0,jc,i,ic,rfl⟩
    exact ⟨i,j0+1,by omega,by omega,by omega,rfl,rfl,rfl,rfl⟩
  · rintro ⟨i,j,jp,ic,jc,aa,ll,bb,cc⟩
    have h : j-1+1=j := by omega
    refine ⟨j-1,by omega,i,by omega,?_⟩
    rw [h]
    cases w with
    | mk k c => cases k; simp_all

theorem longWrite_exact (G : Scan.Adj T) {s : Nat} {A : Holes} (vs : T.valid s) (ns : s≠T.root)
    (l a b : Nat) (c : Int) :
    EWrite.mk ⟨l,a,b⟩ c∈specLongWrites G s A ↔ LongSource G s A a l b c := by
  unfold specLongWrites LongSource
  simp only [List.mem_flatMap,longOfFork_exact,actual_inputs_iff G vs ns]

#print axioms longOfFork_exact
#print axioms longWrite_exact
def entryN (T : RootedTree) (s : Nat) (A : Holes) := (rearPoints T s A).length+3

theorem source_width (G : Scan.Adj T) {s : Nat} {A : Holes} {a l b : Nat} {c : Int}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (h : ESource G s A a l b c) : a+l<entryN T s A ∧ b<3 := by
  have raw := (ESource_exact G vs ns va ha).mp h
  have full := (raw_label_iff G vs ns va ha).mp raw
  obtain ⟨t,p,off,e,cprice⟩ := full
  have z := (code_offer_iff vs ns va ha).mp (init_offer_sound G vs ns off)
  have q := initial_width z vs ns va ha
  change (⟨a,l,b⟩ : State)=initial t at e
  rw [←e] at q
  simp [key,entryN] at q ⊢
  omega

theorem short_width (G : Scan.Adj T) {s : Nat} {A : Holes} {a L b : Nat} {c : Int}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (h : ShortSource G s A L a b c) : a+L<entryN T s A ∧ b<3 :=
  source_width G vs ns va ha (c:=c+(L*(L+1)/2:Nat))
    (Or.inr (Or.inl ⟨L,c,Nat.le_refl _,h,rfl⟩))

def baseWrites (G : Scan.Adj T) (s : Nat) (A : Holes) : List EWrite :=
  directWrites T s A ++ shortWrites G s A ++ specLongWrites G s A

def baseGrid (G : Scan.Adj T) (s : Nat) (A : Holes) : EGrid :=
  applyWrites (newGrid (entryN T s A)) (baseWrites G s A)

theorem base_shape (G : Scan.Adj T) (s : Nat) (A : Holes) :
    shape (baseGrid G s A) (entryN T s A) := write_shape (new_shape _) _

theorem short_payload_bound {G : Scan.Adj T} {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    {w : EWrite} (m : w∈shortWrites G s A) : 3≤w.k.b ∧ keyValid (entryN T s A) w.k := by
  have hm := m
  unfold shortWrites at hm
  obtain ⟨f,mf,mr⟩ := List.mem_flatMap.mp hm
  obtain ⟨r,_,mz⟩ := List.mem_flatMap.mp mr
  obtain ⟨z,_,mw⟩ := List.mem_flatMap.mp mz
  have hz := (shortOfFork_exact G s A f r z w).mp mw
  obtain ⟨allow,fit,i,ic,le,ae,be,ce⟩ := hz
  let b := w.k.b-3
  have bb : w.k.b=b+3 := by dsimp [b]; omega
  have same : w=EWrite.mk ⟨w.k.l,w.k.a,b+3⟩ w.c := by cases w; next k c => cases k; simp_all
  rw [same] at m
  have src := (shortWrite_exact G vs ns _ _ _ _).mp m
  have cap := short_width G vs ns va ha src
  refine ⟨by omega,?_⟩
  unfold keyValid
  omega

theorem base_valid {G : Scan.Adj T} {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    {w : EWrite} (m : w∈baseWrites G s A) : keyValid (entryN T s A) w.k := by
  unfold baseWrites at m
  simp only [List.mem_append] at m
  rcases m with (m|m)|m
  · obtain ⟨aa,bb,ll,eq⟩ := (directWrite_exact T s A w).mp m
    unfold keyValid entryN; omega
  · exact (short_payload_bound vs ns va ha m).2
  · have same : w=EWrite.mk ⟨w.k.l,w.k.a,w.k.b⟩ w.c := by cases w; next k c => cases k; rfl
    rw [same] at m
    have src := (longWrite_exact G vs ns _ _ _ _).mp m
    have cp := source_width G vs ns va ha (Or.inr (Or.inr src))
    unfold keyValid; omega

theorem write_key_iff (ws : List EWrite) (k : EntryKey) (B : Int) :
    (∃ w∈ws, w.k=k ∧ w.c≤B) ↔ ∃ c, EWrite.mk k c∈ws ∧ c≤B := by
  constructor
  · rintro ⟨⟨wk,c⟩,m,e,le⟩
    dsimp at e le
    subst wk
    exact ⟨c,m,le⟩
  · rintro ⟨c,m,h⟩
    exact ⟨⟨k,c⟩,m,rfl,h⟩

theorem base_read_normal (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (l a b : Nat) (valid : a+l<entryN T s A) (hb : b<3) (B : Int) :
    AtMost (getE (baseGrid G s A) ⟨l,a,b⟩) B ↔
      ∃ c : Int, ((a=0 ∧ b=0 ∧ l≤(rearPoints T s A).length ∧ c=DirectCodePrice T s A l) ∨
        LongSource G s A a l b c) ∧ c≤B := by
  unfold baseGrid
  have kv : keyValid (entryN T s A) ⟨l,a,b⟩ := by unfold keyValid; dsimp; omega
  rw [grid_exact _ _ _ kv,write_key_iff]
  constructor
  · rintro ⟨c,m,le⟩
    unfold baseWrites at m
    simp only [List.mem_append] at m
    rcases m with (m|m)|m
    · exact ⟨c,Or.inl ((directWrite_exact T s A _).mp m),le⟩
    · have h := (short_payload_bound vs ns va ha m).1
      change 3≤b at h
      omega
    · exact ⟨c,Or.inr ((longWrite_exact G vs ns _ _ _ _).mp m),le⟩
  · rintro ⟨c,d|q,le⟩
    · exact ⟨c,List.mem_append_left _ (List.mem_append_left _ ((directWrite_exact T s A _).mpr d)),le⟩
    · exact ⟨c,List.mem_append_right _ ((longWrite_exact G vs ns _ _ _ _).mpr q),le⟩

theorem base_read_short (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (l a b : Nat) (valid : a+l<entryN T s A) (hb : b<3) (B : Int) :
    AtMost (getE (baseGrid G s A) ⟨l,a,b+3⟩) B ↔ ∃ c, ShortSource G s A l a b c ∧ c≤B := by
  unfold baseGrid
  have kv : keyValid (entryN T s A) ⟨l,a,b+3⟩ := by unfold keyValid; dsimp; omega
  rw [grid_exact _ _ _ kv,write_key_iff]
  constructor
  · rintro ⟨c,m,le⟩
    unfold baseWrites at m
    simp only [List.mem_append] at m
    rcases m with (m|m)|m
    · have h := ((directWrite_exact T s A _).mp m).2.1
      change b+3=0 at h
      omega
    · exact ⟨c,(shortWrite_exact G vs ns _ _ _ _).mp m,le⟩
    · have src := (longWrite_exact G vs ns _ _ _ _).mp m
      have h := source_width G vs ns va ha (Or.inr (Or.inr src))
      omega
  · rintro ⟨c,src,le⟩
    exact ⟨c,List.mem_append_left _ (List.mem_append_right _ ((shortWrite_exact G vs ns _ _ _ _).mpr src)),le⟩

#print axioms source_width
#print axioms short_width
#print axioms short_payload_bound
#print axioms base_valid
#print axioms base_read_normal
#print axioms base_read_short
theorem drop_row_mem (g : EGrid) (n a b l : Nat) (x : Option Int) :
    x∈(shortRow g n a b).drop l ↔
      ∃ L, l≤L ∧ L<n-a ∧ x=getE g ⟨L,a,b+3⟩ := by
  constructor
  · intro m
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp m
    have q := List.getElem?_eq_some_iff.mpr ⟨hi,e⟩
    rw [List.getElem?_drop,row_get] at q
    by_cases h : l+i<n-a
    · simp [h] at q
      exact ⟨l+i,by omega,h,q.symm⟩
    · simp [h] at q
  · rintro ⟨L,ll,hi,rfl⟩
    have e : l+(L-l)=L := by omega
    have q : ((shortRow g n a b).drop l)[L-l]?=some (getE g ⟨L,a,b+3⟩) := by
      rw [List.getElem?_drop,e,row_get,if_pos hi]
    obtain ⟨h,v⟩ := List.getElem?_eq_some_iff.mp q
    exact List.mem_iff_getElem.mpr ⟨L-l,h,v⟩

theorem short_finished (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (a l b : Nat) (hb : b<3) (B : Int) :
    AtMost (shortCell (shortRow (baseGrid G s A) (entryN T s A) a b) l) B ↔
      ∃ L c : Nat, l≤L ∧ ShortSource G s A L a b c ∧ (c:Int)+(l*(l+1)/2:Nat)≤B := by
  -- All short price sources originate from a feasible raw full-lock source.
  -- They are integral but the signed preparatory charges may have negative
  -- components, hence establish nonnegativity via a fully priced lock length 0.
  have price_nonneg : ∀ L (c : Int), ShortSource G s A L a b c → 0≤c := by
    intro L c src
    have e : ESource G s A a 0 b c := Or.inr (Or.inl ⟨L,c,by omega,src,by simp⟩)
    exact full_label_nonneg ((raw_label_iff G vs ns va ha).mp ((ESource_exact G vs ns va ha).mp e))
  rw [short_cell_iff]
  constructor
  · rintro ⟨x,m,c,e,le⟩
    obtain ⟨L,ll,cap,eq⟩ := (drop_row_mem _ _ _ _ _ _).mp m
    have kv : a+L<entryN T s A := by omega
    have q : AtMost (getE (baseGrid G s A) ⟨L,a,b+3⟩) c := ⟨c,by rw [←eq,e],Int.le_refl _⟩
    obtain ⟨p,src,price⟩ := (base_read_short G vs ns va ha L a b kv hb _).mp q
    have nn := price_nonneg L p src
    refine ⟨L,p.toNat,ll,?_,by omega⟩
    have ee : (p.toNat:Int)=p := by omega
    rwa [ee]
  · rintro ⟨L,c,ll,src,le⟩
    have kv := (short_width G vs ns va ha src).1
    have h := (base_read_short G vs ns va ha L a b kv hb c).mpr ⟨c,src,Int.le_refl _⟩
    obtain ⟨p,eq,price⟩ := h
    refine ⟨some p,?_,p,rfl,by omega⟩
    exact (drop_row_mem _ _ _ _ _ _).mpr ⟨L,ll,by omega,eq.symm⟩

def completedE (G : Scan.Adj T) (s : Nat) (A : Holes) : EGrid :=
  finishGrid (baseGrid G s A) (entryN T s A)

theorem actual_grid_budget (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (a l b : Nat) (cap : a+l<entryN T s A) (hb : b<3) (B : Int) :
    AtMost (getE (completedE G s A) ⟨l,a,b⟩) B ↔
      ∃ c, ESource G s A a l b c ∧ c≤B := by
  unfold completedE
  have kv : keyValid (entryN T s A) ⟨l,a,b⟩ := by unfold keyValid; dsimp; omega
  rw [finish_get (base_shape G s A) _ kv hb B,
      base_read_normal G vs ns va ha l a b cap hb B,
      short_finished G vs ns va ha a l b hb B]
  constructor
  · rintro (⟨c,d|z,le⟩|⟨L,c,ll,src,le⟩)
    · exact ⟨c,Or.inl d,le⟩
    · exact ⟨c,Or.inr (Or.inr z),le⟩
    · exact ⟨(c:Int)+(l*(l+1)/2:Nat),Or.inr (Or.inl ⟨L,c,ll,src,rfl⟩),le⟩
  · rintro ⟨c,d|⟨L,p,ll,src,eq⟩|z,le⟩
    · exact Or.inl ⟨c,Or.inl d,le⟩
    · have eo : ESource G s A a 0 b p := Or.inr (Or.inl ⟨L,p,by omega,src,by simp⟩)
      have nn := full_label_nonneg ((raw_label_iff G vs ns va ha).mp ((ESource_exact G vs ns va ha).mp eo))
      change 0≤p at nn
      have en : (p.toNat:Int)=p := by omega
      exact Or.inr ⟨L,p.toNat,ll,by rwa [en],by omega⟩
    · exact Or.inl ⟨c,Or.inr z,le⟩

theorem grid_min_exact (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (a l b : Nat) (cap : a+l<entryN T s A) (hb : b<3) (c : Int) :
    getE (completedE G s A) ⟨l,a,b⟩=some c ↔
      ESource G s A a l b c ∧ ∀ p, ESource G s A a l b p→c≤p := by
  let cell := getE (completedE G s A) ⟨l,a,b⟩
  have e (B : Int) := actual_grid_budget G vs ns va ha a l b cap hb B
  constructor
  · intro h
    obtain ⟨p,m,pc⟩ := (e c).mp ⟨c,h,Int.le_refl _⟩
    have low (z : Int) (m : ESource G s A a l b z) : c≤z := by
      obtain ⟨v,q,hv⟩ := (e z).mpr ⟨z,m,Int.le_refl _⟩
      rw [h] at q
      simp at q
      omega
    have eq := low p m
    have pe : p=c := by omega
    exact ⟨by rwa [←pe],low⟩
  · rintro ⟨m,low⟩
    obtain ⟨p,q,pc⟩ := (e c).mpr ⟨c,m,Int.le_refl _⟩
    obtain ⟨v,h,hv⟩ := (e p).mp ⟨p,q,Int.le_refl _⟩
    have z := low v h
    have pe : p=c := by omega
    rwa [pe] at q

#print axioms drop_row_mem
#print axioms short_finished
#print axioms actual_grid_budget
#print axioms grid_min_exact
end P2775Temporal.AFBridge