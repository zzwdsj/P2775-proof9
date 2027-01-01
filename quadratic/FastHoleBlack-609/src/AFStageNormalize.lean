import AFStageHighCover
namespace AFStageNormalize
open P2775Temporal P2775Temporal.AFBridge
open AFMainLocal AFPrice AFPricePhysical
theorem map_asLabel_entry (xs:List P2775Temporal.AFBridge.Label): (xs.map asEntry).map asLabel=xs:=by
  simp [List.map_map,Function.comp_def,as_label_entry]

theorem keep_trim_eq (n:Nat) (xs:List P2775Temporal.AFBridge.Label) (cap:trimCap n xs) (v:P2775Temporal.AFBridge.Label) (vm:v∈xs):
    trimKeep n (trimArray n xs) v=keepTrim (xs.map asEntry) (asEntry v):=by
  have hcap:=cap v vm
  have b:=trim_array_exact n xs (net v.v) cap (trim_net_bounds n v hcap.1 hcap.2.1 hcap.2.2)
  have best:=trim_best_spec (net v.v) xs
  have old:=minZero_ok (asEntry v) (xs.map asEntry)
  unfold trimKeep keepTrim
  rw [b]
  cases e:trimBest (net v.v) xs with
  | none=>
    rw [e] at best
    cases f:minZero (asEntry v) (xs.map asEntry) with
    | none=>rfl
    | some w=>
      rw [f] at old
      obtain ⟨u,um,rfl⟩:=List.mem_map.mp old.1
      have h:trimEligible (net v.v) u=true:=by
        unfold trimEligible
        exact decide_eq_true ⟨old.2.1,old.2.2.1⟩
      obtain ⟨z,hz,_⟩:=best.2 u um h
      contradiction
  | some u=>
    rw [e] at best
    obtain ⟨um,ue⟩:=best.1 u rfl
    have ue':u.v.l=0∧net u.v=net v.v:=by simpa [trimEligible] using ue
    cases f:minZero (asEntry v) (xs.map asEntry) with
    | none=>
      rw [f] at old
      exact False.elim (old (asEntry u) (List.mem_map.mpr ⟨u,um,rfl⟩) ue')
    | some w=>
      rw [f] at old
      obtain ⟨z,zm,rfl⟩:=List.mem_map.mp old.1
      have cmp:=old.2.2.2 (asEntry u) (List.mem_map.mpr ⟨u,um,rfl⟩) ue'.1 ue'.2
      have ze:trimEligible (net v.v) z=true:=by unfold trimEligible;exact decide_eq_true ⟨old.2.1,old.2.2.1⟩
      obtain ⟨a,ae,al⟩:=best.2 z zm ze
      have eq:u=a:=Option.some.inj ae
      subst a
      have cmp':z.c≤u.c∧(z.c=u.c→z.v.b≤u.v.b):=cmp
      unfold LexLabel at al
      have ec:z.c=u.c:=by omega
      have eb:z.v.b=u.v.b:=by have :=cmp'.2 ec;omega
      simp [asEntry,ec,eb]

theorem trim_entries (n:Nat) (xs:List P2775Temporal.AFBridge.Label) (cap:trimCap n xs):
    (trimLabels n xs).map asEntry=trim (xs.map asEntry):=by
  unfold trimLabels trim
  rw [List.filter_map]
  apply congrArg (List.map asEntry)
  exact List.filter_congr (fun v hv=>keep_trim_eq n xs cap v hv)

theorem directory_entries (xs:List P2775Temporal.AFBridge.Label):
    directory (xs.map asEntry)=(compress xs).map asEntry:=by
  rw [directory,map_asLabel_entry]
#print axioms keep_trim_eq
#print axioms trim_entries
#print axioms directory_entries
end AFStageNormalize
