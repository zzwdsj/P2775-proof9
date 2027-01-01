import AFChainCostBound
namespace P2775Temporal.AFBridge

open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan

theorem fast_box_subset (w : CurveBox) (ok:w.ok) (z : EWrite) (mem:z∈fastBox w) :
    z∈rawBox w := by
  obtain ⟨v,i,vp,vh,ic,e⟩ := (fast_box_mem w z).mp mem
  let m:=scanRows (entryRows w.peer w.arm w.fixed w.d w.H w.start v)
    (entryUpper w.H w.fixed.length w.hi) (max w.lo v) i
  have mn := curve_box_min w ok v i vp vh ic
  change w.lo≤m ∧ m≤w.hi ∧ v≤m ∧ i≤w.H+w.fixed.length-m ∧ _ at mn
  exact (raw_box_mem w z).mpr ⟨m,v,i,mn.1,mn.2.1,vp,mn.2.2.1,mn.2.2.2.1,e⟩

theorem carry_selected_subset (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs:T.valid s) (ns:s≠T.root) (w : EWrite) (m:w∈carrySelected G s A) :
    w∈specLongWrites G s A := by
  obtain ⟨x,mx,mw⟩:=List.mem_flatMap.mp m
  obtain ⟨par,ok⟩:=all_specs_good G vs ns mx
  have e:=fast_box_subset (x.curve G s A) ok w ((carry_box_mem _ _).mp mw)
  have a:=(raw_box_exact G s A x.u x.y x.d x.blocked x.lo x.hi x.walk x.need par ok w).mp e
  obtain ⟨f,mf,wm⟩:=List.mem_flatMap.mp a
  have ff:=(all_specs_inputs G s A f).mp (List.mem_flatMap.mpr ⟨x,mx,mf⟩)
  exact List.mem_flatMap.mpr ⟨f,ff,wm⟩

theorem fast_writes_subset (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs:T.valid s) (ns:s≠T.root) (ha:A s=true) (w : EWrite)
    (m:w∈fastAllWrites G s A) : w∈baseWrites G s A := by
  unfold fastAllWrites at m
  unfold baseWrites
  rcases List.mem_append.mp m with h|h
  · rcases List.mem_append.mp h with a|b
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ((direct_fast_exact G vs ns ha w).mp a))))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ((short_writes_fast_exact G s A w).mp b))))
  · rw [build_once_selected_exact,cached_selected_exact G vs ns] at h
    exact List.mem_append.mpr (Or.inr (carry_selected_subset G vs ns w h))

theorem fast_all_write_cost (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true) (nmax:T.vertices.length≤1000)
    (w : EWrite) (m:w∈fastAllWrites G s A) : 0≤w.c ∧ w.c≤40000000 :=
  base_write_inf G vs ns va ha nmax (fast_writes_subset G vs ns ha w m)

theorem whole_fast_cost (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true) :
    CostRange 0 (40*(T.vertices.length*T.vertices.length:Nat)) (wholeFastLabels G s A) := by
  intro v vm
  have m: v∈entranceLabels G s A := (whole_fast_label_exact G vs ns ha v).mp vm
  obtain ⟨a,l,b,e⟩:=emitted_nat _ _ _ _ m
  have eq:v=Label.mk ⟨a,l,b⟩ v.c := by cases v; simp_all
  rw [eq] at m
  have eb:=(entrance_label_exact G vs ns va ha a l b v.c).mp m
  exact source_cost_bound G vs ns va ha eb.1

#print axioms fast_box_subset
#print axioms carry_selected_subset
#print axioms fast_writes_subset
#print axioms fast_all_write_cost
#print axioms whole_fast_cost

end P2775Temporal.AFBridge