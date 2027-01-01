import AFHoleGeometry
import StaticEntryBlackBridge

namespace AFPhysicalHoleCap
open AFHoleCap AFHoleGeometry P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s : Nat} {A : Holes}

theorem physical_H (G : Scan.Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true)
    {a l b : Nat} {c : Int} (entry : Label.mk ⟨a,l,b⟩ c∈entranceLabels G s A)
    {u t rs ss} (pre : Raw ⟨a,l,b⟩ rs u) (post : Raw u ss t)
    (shape : rs++ss=rows T s A) (ht : Finished t) :
    u.a+u.l≤(H T A : Int)+3 ∧ u.b≤(H T A : Int) := by
  have hRear := net_real_entry G a l b c entry (rear_positive vs ns va ha)
  have hFront : budget rs+budget ss=budget (rows T s A) := by rw [←budget_append,shape]
  have h := hole_cap pre post ht (rearH T s A:Int) (budget (rows T s A)) hRear (by omega)
  have eq := real_holes_partition vs ns va ha
  unfold rearH at *
  omega

theorem leaf_rear (G : Scan.Adj T) (vs : T.valid s) (ns : s≠T.root)
    (ha : A s=true) (hk : G.kids s=[]) :
    (rearPoints T s A).length=1 := by
  have h := (G.base_perm vs ns ha).length_eq
  simp [Adj.sideDepths,hk] at h
  exact h.symm

theorem leaf_input (G : Scan.Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (hk : G.kids s=[])
    {a l b : Nat} {c : Int} (entry : Label.mk ⟨a,l,b⟩ c∈entranceLabels G s A) :
    a=0 ∧ b=0 ∧ l≤1 := by
  have em : afInputs G s A=[] := by simp [afInputs,afSeeds,Adj.cppDeep,hk]
  have h := ((entrance_label_exact G vs ns va ha a l b c).mp entry).1
  rcases h with h|h|h
  · have p := leaf_rear G vs ns ha hk
    exact ⟨h.1,h.2.1,by omega⟩
  · obtain ⟨L,c',_,hh,_⟩ := h
    simp [ShortSource,em] at hh
  · simp [LongSource,em] at h

theorem physical_leaf_H (G : Scan.Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (hk : G.kids s=[])
    {a l b : Nat} {c : Int} (entry : Label.mk ⟨a,l,b⟩ c∈entranceLabels G s A)
    {u t rs ss} (pre : Raw ⟨a,l,b⟩ rs u) (post : Raw u ss t)
    (shape : rs++ss=rows T s A) (ht : Finished t) :
    u.a+u.l≤(H T A : Int)+1 ∧ u.b≤(H T A : Int) := by
  obtain ⟨aa,bb,ll⟩ := leaf_input G vs ns va ha hk entry
  have hRear : AFHoleCap.net ⟨a,l,b⟩≤1 := by simp [AFHoleCap.net,aa,bb]; omega
  have rear := leaf_rear G vs ns ha hk
  have eq := real_holes_partition vs ns va ha
  unfold rearH at eq
  rw [rear] at eq
  have hFront : budget rs+budget ss=budget (rows T s A) := by rw [←budget_append,shape]
  exact leaf_hole_cap pre post ht (H T A:Int) hRear (by omega)

theorem strict_raw {u t rs cs} (h : BlackCapBridge.Trace u rs cs t) : Raw u rs t := by
  induction h with
  | nil s => exact .nil _
  | cons g _ tail ih => exact .cons g ih

theorem physical_min_cap (G : Scan.Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true)
    {a l b : Nat} {c : Int} (entry : Label.mk ⟨a,l,b⟩ c∈entranceLabels G s A)
    {u t rs ss ps qs} (pre : BlackCapBridge.Trace ⟨a,l,b⟩ rs ps u)
    (post : BlackCapBridge.Trace u ss qs t)
    (shape : rs++ss=rows T s A) (ht : Finished t) :
    u.a.toNat+u.l.toNat≤min (H T A+3) (2*StaticEntryBlackBridge.blackCount rs ss+4) ∧
    u.b.toNat≤min (H T A) (2*StaticEntryBlackBridge.blackCount rs ss+4) := by
  obtain ⟨hH,hbH⟩ := physical_H G vs ns va ha entry (strict_raw pre) (strict_raw post) shape ht
  have eb := real_entry_bound G a l b c entry
  have hv : Valid ⟨a,l,b⟩ := by simp [Valid]
  have ⟨hB,hbB⟩ := StaticEntryBlackBridge.actual_key_bound pre post hv ht (by simp; omega)
  obtain ⟨hu,_,_,_,_,_,_,_,_⟩ := BlackCap.book (BlackCapBridge.exact_trace pre) (BlackCapBridge.valid hv)
  change 0≤u.a ∧ 0≤u.l ∧ 0≤u.b at hu
  omega

theorem physical_leaf_min_cap (G : Scan.Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (hk : G.kids s=[])
    {a l b : Nat} {c : Int} (entry : Label.mk ⟨a,l,b⟩ c∈entranceLabels G s A)
    {u t rs ss ps qs} (pre : BlackCapBridge.Trace ⟨a,l,b⟩ rs ps u)
    (post : BlackCapBridge.Trace u ss qs t)
    (shape : rs++ss=rows T s A) (ht : Finished t) :
    u.a.toNat+u.l.toNat≤min (H T A+1) (2*StaticEntryBlackBridge.blackCount rs ss) ∧
    u.b.toNat≤min (H T A) (2*StaticEntryBlackBridge.blackCount rs ss) := by
  obtain ⟨hH,hbH⟩ := physical_leaf_H G vs ns va ha hk entry (strict_raw pre) (strict_raw post) shape ht
  obtain ⟨_,hb,_⟩ := leaf_input G vs ns va ha hk entry
  have hv : Valid ⟨a,l,b⟩ := by simp [Valid]
  have ⟨hB,hbB⟩ := StaticEntryBlackBridge.leaf_key_bound pre post hv ht (by simp [hb])
  obtain ⟨hu,_,_,_,_,_,_,_,_⟩ := BlackCap.book (BlackCapBridge.exact_trace pre) (BlackCapBridge.valid hv)
  change 0≤u.a ∧ 0≤u.l ∧ 0≤u.b at hu
  omega

theorem raw_valid {s u rs} (h : Raw s rs u) (hs : Valid s) : Valid u := by
  induction h with
  | nil s => exact hs
  | cons g tail ih => exact ih (out_valid g)

-- The pure H cap needs no black-count parking exchange hypothesis.
theorem H_capped_E (G : Scan.Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true)
    {a l b : Nat} {c : Int} (entry : Label.mk ⟨a,l,b⟩ c∈entranceLabels G s A)
    {u t rs ss} (pre : Raw ⟨a,l,b⟩ rs u) (post : Raw u ss t)
    (shape : rs++ss=rows T s A) (ht : Finished t)
    (inf : Int) (offers : List StaticEntryClip.Entry) :
    StaticEntryClip.answer inf (offers.filterMap (StaticEntryClip.clip (H T A+3)))
      u.a.toNat u.l.toNat u.b.toNat =
    StaticEntryClip.answer inf offers u.a.toNat u.l.toNat u.b.toNat := by
  have h := (physical_H G vs ns va ha entry pre post shape ht).1
  have hu := raw_valid pre (by simp [Valid])
  unfold Valid at hu
  have cap : u.a.toNat+u.l.toNat≤H T A+3 := by omega
  exact StaticEntryClip.exact_capped_E _ _ _ _ _ _ cap

theorem raw_split {s t rs ss} (h : Raw s (rs++ss) t) :
    ∃ u, Raw s rs u ∧ Raw u ss t := by
  induction rs generalizing s with
  | nil => exact ⟨s,.nil s,h⟩
  | cons r rs ih =>
    cases h with
    | cons g tail =>
      obtain ⟨u,p,q⟩ := ih tail
      exact ⟨u,.cons g p,q⟩

-- Every cut of a full *original* GreedyRun has a witnessed H-bounded state.
-- This avoids assuming an arbitrary path can be split outside the model.
theorem greedy_H_cut (G : Scan.Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true)
    {a l b : Nat} {c n : Int} (entry : Label.mk ⟨a,l,b⟩ c∈entranceLabels G s A)
    (run : GreedyRun ⟨a,l,b⟩ (rows T s A) n)
    (rs ss : List Layer) (shape : rs++ss=rows T s A) :
    ∃ u t, Raw ⟨a,l,b⟩ rs u ∧ Raw u ss t ∧ Finished t ∧
      u.a+u.l≤(H T A : Int)+3 ∧ u.b≤(H T A : Int) := by
  obtain ⟨t,g,fin⟩ := raw_of_greedy run
  rw [←shape] at g
  obtain ⟨u,p,q⟩ := raw_split g
  have h := physical_H G vs ns va ha entry p q shape fin
  exact ⟨u,t,p,q,fin,h⟩

#print axioms raw_split
#print axioms greedy_H_cut
#print axioms physical_leaf_min_cap
#print axioms H_capped_E
#print axioms physical_H
#print axioms leaf_rear
#print axioms leaf_input
#print axioms physical_leaf_H
#print axioms strict_raw
#print axioms physical_min_cap
end AFPhysicalHoleCap

