import AFGrid
namespace P2775Temporal.AFBridge
open Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

def readLabels (g : EGrid) (n task holes : Nat) : List Label :=
  (List.range (min n (task+1))).flatMap fun l =>
  (List.range (min (n-l) (task-l+1))).flatMap fun a =>
  (List.range (min 3 (holes+1))).filterMap fun b =>
    (getE g ⟨l,a,b⟩).map (fun c=>⟨⟨a,l,b⟩,c⟩)

theorem read_label_exact (g : EGrid) (n task holes a l b : Nat) (c : Int) :
    Label.mk ⟨a,l,b⟩ c∈readLabels g n task holes ↔
      a+l<n ∧ a+l≤task ∧ b<3 ∧ b≤holes ∧ getE g ⟨l,a,b⟩=some c := by
  unfold readLabels
  simp only [List.mem_flatMap,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨l',hl,a',ha,b',hb,eq⟩
    cases h : getE g ⟨l',a',b'⟩ with
    | none => simp [h] at eq
    | some p =>
      simp [h] at eq
      obtain ⟨⟨ea,el,eb⟩,rfl⟩ := eq
      have ea' : a'=a := by omega
      have el' : l'=l := by omega
      have eb' : b'=b := by omega
      subst a'; subst l'; subst b'
      simp only [Nat.lt_min] at hl ha hb
      exact ⟨by omega,by omega,by omega,by omega,h⟩
  · rintro ⟨al,tk,bl,bh,eq⟩
    refine ⟨l,Nat.lt_min.mpr ⟨by omega,by omega⟩,a,Nat.lt_min.mpr ⟨by omega,by omega⟩,
      b,Nat.lt_min.mpr ⟨bl,by omega⟩,?_⟩
    simp [eq]

def entranceLabels (G : Scan.Adj T) (s : Nat) (A : Holes) :=
  readLabels (completedE G s A) (entryN T s A)
    ((Scan.rows T s A).map targets).sum ((Scan.rows T s A).map holes).sum

theorem entrance_label_exact (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (a l b : Nat) (c : Int) :
    Label.mk ⟨a,l,b⟩ c∈entranceLabels G s A ↔ EBest G s A a l b c := by
  unfold entranceLabels EBest
  rw [read_label_exact]
  constructor
  · rintro ⟨cap,tk,hb,bh,eq⟩
    obtain ⟨src,mn⟩ := (grid_min_exact G vs ns va ha a l b cap hb c).mp eq
    have sz := source_width G vs ns va ha src
    refine ⟨src,?_,mn⟩
    unfold InBounds key entryN at *
    dsimp
    exact ⟨by omega,by omega,by omega,by omega⟩
  · rintro ⟨src,bd,mn⟩
    obtain ⟨cap,hb⟩ := source_width G vs ns va ha src
    have eq := (grid_min_exact G vs ns va ha a l b cap hb c).mpr ⟨src,mn⟩
    unfold InBounds key at bd
    dsimp at bd
    exact ⟨cap,by omega,hb,by omega,eq⟩

theorem emitted_nat (g : EGrid) (n task holes : Nat) {v : Label}
    (m : v∈readLabels g n task holes) : ∃ a l b : Nat, v.v=⟨a,l,b⟩ := by
  unfold readLabels at m
  obtain ⟨l,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨a,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨b,_,m⟩ := List.mem_filterMap.mp m
  cases h : getE g ⟨l,a,b⟩ with
  | none => simp [h] at m
  | some c =>
    change (getE g ⟨l,a,b⟩).map (fun c => Label.mk ⟨a,l,b⟩ c)=some v at m
    rw [h] at m
    have eq : Label.mk ⟨a,l,b⟩ c=v := Option.some.inj m
    subst v
    exact ⟨a,l,b,rfl⟩

def EListBudget (G : Scan.Adj T) (W : World) (B : Nat) :=
  ∃ v∈entranceLabels G W.robot W.holes, ∃ n, GreedyRun v.v (Scan.rows T W.robot W.holes) n ∧
    v.c+n+T.dep W.robot≤(B:Int)

theorem e_list_budget_iff (G : Scan.Adj T) {W : World}
    (vs : T.valid W.robot) (ns : W.robot≠T.root) (va : ValidHoles T.cutTree W.holes)
    (ha : W.holes W.robot=true) (B : Nat) :
    SolvesWithin T W B ↔ EListBudget G W B := by
  rw [solves_E_init G vs ns va ha B]
  unfold EListBudget EBudget
  constructor
  · rintro ⟨a,l,b,c,n,he,g,le⟩
    exact ⟨⟨⟨a,l,b⟩,c⟩,(entrance_label_exact G vs ns va ha _ _ _ _).mpr he,n,g,le⟩
  · rintro ⟨v,m,n,g,le⟩
    obtain ⟨a,l,b,e⟩ := emitted_nat _ _ _ _ m
    have ee : v=Label.mk ⟨a,l,b⟩ v.c := by cases v; simp_all
    rw [ee] at m g le
    exact ⟨a,l,b,v.c,n,(entrance_label_exact G vs ns va ha _ _ _ _).mp m,g,le⟩

#print axioms read_label_exact
#print axioms entrance_label_exact
#print axioms e_list_budget_iff
def WriteCover (ws xs : List EWrite) : Prop :=
  ∀ k B, (∃ w∈ws, w.k=k ∧ w.c≤B)↔∃ w∈xs, w.k=k ∧ w.c≤B

theorem read_eq_of_budget_eq (a b : Option Int) (h : ∀ B, AtMost a B↔AtMost b B) : a=b := by
  cases a <;> cases b
  · rfl
  · rename_i b
    have e : AtMost (some b) b := ⟨b,rfl,Int.le_refl _⟩
    have q := (h b).mpr e
    simp [AtMost] at q
  · rename_i a
    have e : AtMost (some a) a := ⟨a,rfl,Int.le_refl _⟩
    have q := (h a).mp e
    simp [AtMost] at q
  · rename_i a b
    have p := (h a).mp ⟨a,rfl,Int.le_refl _⟩
    have q := (h b).mpr ⟨b,rfl,Int.le_refl _⟩
    simp [AtMost] at p q
    congr
    omega

theorem cover_append (v : List EWrite) {ws xs : List EWrite} (cover : WriteCover ws xs) :
    WriteCover (v++ws) (v++xs) := by
  intro k B
  constructor
  · rintro ⟨w,m,e,le⟩
    rcases List.mem_append.mp m with m|m
    · exact ⟨w,List.mem_append_left _ m,e,le⟩
    · obtain ⟨w',m,e,le⟩ := (cover k B).mp ⟨w,m,e,le⟩
      exact ⟨w',List.mem_append_right _ m,e,le⟩
  · rintro ⟨w,m,e,le⟩
    rcases List.mem_append.mp m with m|m
    · exact ⟨w,List.mem_append_left _ m,e,le⟩
    · obtain ⟨w',m,e,le⟩ := (cover k B).mpr ⟨w,m,e,le⟩
      exact ⟨w',List.mem_append_right _ m,e,le⟩

theorem cover_grid (n : Nat) {ws xs : List EWrite} (cover : WriteCover ws xs)
    (k : EntryKey) (valid : keyValid n k) :
    getE (applyWrites (newGrid n) ws) k=getE (applyWrites (newGrid n) xs) k := by
  apply read_eq_of_budget_eq
  intro B
  rw [grid_exact _ _ _ valid,grid_exact _ _ _ valid]
  exact cover k B

theorem cover_row (n a b : Nat) (hb : b<3) {ws xs : List EWrite} (cover : WriteCover ws xs) :
    shortRow (applyWrites (newGrid n) ws) n a b=shortRow (applyWrites (newGrid n) xs) n a b := by
  unfold shortRow
  apply List.map_congr_left
  intro l m
  have h := List.mem_range.mp m
  have k : keyValid n ⟨l,a,b+3⟩ := by unfold keyValid; dsimp; omega
  exact cover_grid n cover _ k

theorem cover_finish (n : Nat) {ws xs : List EWrite} (cover : WriteCover ws xs)
    (k : EntryKey) (valid : keyValid n k) (hb : k.b<3) :
    getE (finishGrid (applyWrites (newGrid n) ws) n) k=
      getE (finishGrid (applyWrites (newGrid n) xs) n) k := by
  apply read_eq_of_budget_eq
  intro B
  rw [finish_get (write_shape (new_shape n) ws) _ valid hb,
      finish_get (write_shape (new_shape n) xs) _ valid hb,
      cover_grid n cover _ valid,cover_row n k.a k.b hb cover]

def acceleratedE (G : Scan.Adj T) (s : Nat) (A : Holes) (selected : List EWrite) :=
  finishGrid (applyWrites (newGrid (entryN T s A))
    (directWrites T s A++shortWrites G s A++selected)) (entryN T s A)

theorem accelerated_cell (G : Scan.Adj T) (s : Nat) (A : Holes) {selected : List EWrite}
    (cover : WriteCover selected (specLongWrites G s A))
    (k : EntryKey) (valid : keyValid (entryN T s A) k) (hb : k.b<3) :
    getE (acceleratedE G s A selected) k=getE (completedE G s A) k := by
  exact cover_finish _ (cover_append _ cover) k valid hb

def acceleratedLabels (G : Scan.Adj T) (s : Nat) (A : Holes) (selected : List EWrite) :=
  readLabels (acceleratedE G s A selected) (entryN T s A)
    ((Scan.rows T s A).map targets).sum ((Scan.rows T s A).map holes).sum

theorem accelerated_label_exact (G : Scan.Adj T) (s : Nat) (A : Holes) {selected : List EWrite}
    (cover : WriteCover selected (specLongWrites G s A)) (v : Label) :
    v∈acceleratedLabels G s A selected ↔ v∈entranceLabels G s A := by
  constructor
  · intro m
    obtain ⟨a,l,b,e⟩ := emitted_nat _ _ _ _ m
    have v' : v=Label.mk ⟨a,l,b⟩ v.c := by cases v; simp_all
    rw [v'] at m ⊢
    unfold acceleratedLabels at m
    unfold entranceLabels
    rw [read_label_exact] at m ⊢
    obtain ⟨cap,tk,hb,bh,eq⟩ := m
    have kv : keyValid (entryN T s A) ⟨l,a,b⟩ := by unfold keyValid; dsimp; omega
    rw [accelerated_cell G s A cover _ kv hb] at eq
    exact ⟨cap,tk,hb,bh,eq⟩
  · intro m
    obtain ⟨a,l,b,e⟩ := emitted_nat _ _ _ _ m
    have v' : v=Label.mk ⟨a,l,b⟩ v.c := by cases v; simp_all
    rw [v'] at m ⊢
    unfold entranceLabels at m
    unfold acceleratedLabels
    rw [read_label_exact] at m ⊢
    obtain ⟨cap,tk,hb,bh,eq⟩ := m
    have kv : keyValid (entryN T s A) ⟨l,a,b⟩ := by unfold keyValid; dsimp; omega
    rw [accelerated_cell G s A cover _ kv hb]
    exact ⟨cap,tk,hb,bh,eq⟩

theorem accelerated_budget (G : Scan.Adj T) {W : World}
    (vs : T.valid W.robot) (ns : W.robot≠T.root) (va : ValidHoles T.cutTree W.holes)
    (ha : W.holes W.robot=true) (B : Nat) {selected : List EWrite}
    (cover : WriteCover selected (specLongWrites G W.robot W.holes)) :
    SolvesWithin T W B ↔
      ∃ v∈acceleratedLabels G W.robot W.holes selected, ∃ n,
        GreedyRun v.v (Scan.rows T W.robot W.holes) n ∧
        v.c+n+T.dep W.robot≤(B:Int) := by
  rw [e_list_budget_iff G vs ns va ha B]
  unfold EListBudget
  simp only [accelerated_label_exact G W.robot W.holes cover]

#print axioms read_eq_of_budget_eq
#print axioms cover_grid
#print axioms cover_finish
#print axioms accelerated_cell
#print axioms accelerated_label_exact
#print axioms accelerated_budget
end P2775Temporal.AFBridge