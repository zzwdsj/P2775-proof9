import LocalReplacement

namespace P2775Actual
open P2775Matching P2775Staged P2775Local

def identity (xs : List Nat) : PairList Nat := xs.map (fun x => (x,x))

theorem identity_src (xs : List Nat) : src (identity xs)=xs := by
  simp [src,identity,List.map_map,Function.comp_def]

theorem identity_dst (xs : List Nat) : dst (identity xs)=xs := by
  simp [dst,identity,List.map_map,Function.comp_def]

theorem identity_cost (d : Nat→Nat→Nat) (diag : ∀ x, d x x=0) (xs : List Nat) :
    cost d (identity xs)=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [identity,cost,diag] using ih

theorem step_matching (d : Nat→Nat→Nat) (diag : ∀ x, d x x=0)
    (hs : List Nat) (u v : Nat) (nd : hs.Nodup)
    (hu : holeSet hs u=true) (hv : holeSet hs v=false) :
    ∃ ts, ∃ p : PairList Nat, ts.Nodup ∧
      (src p).Perm hs ∧ (dst p).Perm ts ∧
      holeSet ts=shift (holeSet hs) (u,v) ∧ cost d p=d u v := by
  have hu' := (holeSet_true _ _).1 hu
  have hv' := (holeSet_false _ _).1 hv
  rcases pull_front hu' with ⟨r,hr⟩
  let ts := v::r
  let pair := (u,v)::identity r
  have nd' := List.nodup_cons.mp (hr.nodup_iff.mp nd)
  have hvr : v∉r := fun h => hv' (hr.mem_iff.mpr (List.mem_cons.mpr (.inr h)))
  have ndts : ts.Nodup := List.nodup_cons.mpr ⟨hvr,nd'.2⟩
  have he : sourceEdit v (identity hs) (identity ts) (some u) := by
    refine ⟨r,?_,?_⟩
    · simpa [identity_src] using hr
    · simp [identity_src,ts]
  have hf : pivotFact (fun _=>True) u v (identity hs) (some u) := by
    simp [pivotFact,identity_src,hv']
  have eq := (edit_shift he hf (by simpa [identity_src] using nd)).2.2.2.symm
  refine ⟨ts,pair,ndts,?_,?_,?_,?_⟩
  · simpa [pair,src,identity,List.map_map,Function.comp_def] using hr.symm
  · simp [pair,dst,identity,List.map_map,Function.comp_def,ts]
  · simpa [identity_src] using eq
  · simp [pair,cost,identity_cost d diag]

-- Actual old plans with separated obstacle cost and robot step count.
-- A hole exchange is permitted only between an empty endpoint and a
-- nonempty endpoint along a legal robot-avoiding path.
variable (d : Nat→Nat→Nat) (avoid : Nat→Nat→Nat→Prop) (adj : Nat→Nat→Prop)

inductive Counted : Nat→Nat→World→World→Prop where
  | nil (w) : Counted 0 0 w w
  | exchange {r a e o c w} :
    e.1≠e.2 → e.1≠r → e.2≠r →
    a e.1=true → a e.2=false → avoid r e.1 e.2 →
    Counted o c ⟨r,shift a e⟩ w →
    Counted (d e.1 e.2+o) c ⟨r,a⟩ w
  | robot {r v a o c w} :
    adj r v → a r=true → a v=true →
    Counted o c ⟨v,a⟩ w → Counted o (c+1) ⟨r,a⟩ w

variable {d avoid adj}

-- Any legal old plan induces a matching between its initial and final
-- hole configurations of cost AT MOST the old obstacle movement cost.
-- The proof composes the exact-cost single-exchange matching for each
-- obstacle move; robot moves leave the hole configuration unchanged.
theorem matching_of_plan (diag : ∀ a, d a a=0)
    (triangle : ∀ a b c, d a c≤d a b+d b c)
    {o c s t} (h : Counted d avoid adj o c s t) :
    ∀ hs : List Nat, hs.Nodup → holeSet hs=s.holes →
      ∃ ts, ∃ p : PairList Nat, ts.Nodup ∧ holeSet ts=t.holes ∧
        (src p).Perm hs ∧ (dst p).Perm ts ∧ cost d p≤o := by
  induction h with
  | nil w =>
    intro hs nd he
    exact ⟨hs,identity hs,nd,he,by simp [identity_src],by simp [identity_dst],by simp [identity_cost d diag]⟩
  | @exchange r a e o c w hne h1 h2 hu hv hlegal tail ih =>
    intro hs nd he
    rcases step_matching d diag hs e.1 e.2 nd (by rw [he];exact hu) (by rw [he];exact hv) with
      ⟨mid,p,hnd,hps,hpt,heq,hpc⟩
    rcases ih mid hnd (by rw [heq,he]) with ⟨ts,q,htnd,hte,hqs,hqt,hqc⟩
    have hpq : (dst p).Perm (src q) := hpt.trans hqs.symm
    rcases compose d triangle p q hpq with ⟨m,hms,hmt,hmc⟩
    exact ⟨ts,m,htnd,hte,hms.trans hps,hmt.trans hqt,by omega⟩
  | @robot r v a o c w hedge h1 h2 tail ih =>
    intro hs nd he
    exact ih hs nd he


-- End-to-end local replacement from two REAL old motion-plan fragments.
-- The midpoint is any actual configuration at which the chosen side
-- neighbour z is empty. All geometry assumptions are explicit.
theorem replace_actual_loop
    (diag : ∀ a, d a a=0)
    (triangle : ∀ a b c, d a c≤d a b+d b c)
    (symm : ∀ a b, d a b=d b a)
    (P Z : Nat→Prop) (p0 v z q0 A B : Nat)
    (a b : Holes) (mid : World) (o₁ o₂ c₁ c₂ : Nat)
    (first : Counted d avoid adj o₁ c₁ ⟨p0,a⟩ mid)
    (second : Counted d avoid adj o₂ c₂ mid ⟨q0,b⟩)
    (E : List Nat) (hE : E.Nodup) (eSet : holeSet E=a)
    (geo : Geometry P Z p0 z q0 avoid)
    (ha : a A=true) (hb : b B=true) (hz : mid.holes z=true)
    (haZ : ¬Z A) (hbZ : ¬Z B)
    (ha2 : d A z≤2) (hb2 : d B z≤2)
    (hnearA : ∀ x, ¬Z x → d x A≤d x z)
    (hnearB : ∀ x, ¬Z x → d x B≤d x z)
    (entryP : a p0=true) (entryV : a v=true)
    (exitQ : b q0=true) (exitV : b v=true)
    (hnv : ¬Z v) (hpA : p0≠A) (hvA : v≠A)
    (hqB : q0≠B) (hvB : v≠B)
    (adj1 : adj p0 v) (adj2 : adj v z) (adj3 : adj z v) (adj4 : adj v q0)
    (entryAccess : ∀ x, (Z x∨x=A) → x≠p0 ∧ z≠p0 ∧ avoid p0 x z)
    (exitAccess : ∀ x, (Z x∨x=B) → x≠q0 ∧ z≠q0 ∧ avoid q0 z x) :
    ∃ k, Plan d avoid adj k ⟨p0,a⟩ ⟨q0,b⟩ ∧
      k ≤ o₁+o₂+4+(if a z then 0 else 2)+(if b z then 0 else 2) := by
  rcases matching_of_plan diag triangle first E hE eSet with
    ⟨M,p,hM,mSet,hps,hpt,hpc⟩
  rcases matching_of_plan diag triangle second M hM mSet with
    ⟨F,forward,hF,fSet,hqs,hqt,hqc⟩
  let q := reverseMatch forward
  have hqS : (src q).Perm F := by simpa [q,reverse_src] using hqt
  have hqT : (dst q).Perm M := by simpa [q,reverse_dst] using hqs
  have hpSet := (holeSet_perm hps).trans eSet
  have hmSet := (holeSet_perm hpt).trans mSet
  have hqSet := (holeSet_perm hqS).trans fSet
  have ha' : A∈src p := (holeSet_true _ _).mp (by rw [hpSet];exact ha)
  have hb' : B∈src q := (holeSet_true _ _).mp (by rw [hqSet];exact hb)
  have hz' : z∈dst p := (holeSet_true _ _).mp (by rw [hmSet];exact hz)
  have ep' : p0∈src p := (holeSet_true _ _).mp (by rw [hpSet];exact entryP)
  have ev' : v∈src p := (holeSet_true _ _).mp (by rw [hpSet];exact entryV)
  have fq' : q0∈src q := (holeSet_true _ _).mp (by rw [hqSet];exact exitQ)
  have fv' : v∈src q := (holeSet_true _ _).mp (by rw [hqSet];exact exitV)
  rcases full_local_replacement diag triangle symm P Z p0 v z q0 A B p q geo
    ha' hb' hz' (hpt.trans hqT.symm)
    (hps.nodup_iff.mpr hE) (hqS.nodup_iff.mpr hF)
    haZ hbZ ha2 hb2 hnearA hnearB ep' ev' fq' fv'
    hnv hpA hvA hqB hvB adj1 adj2 adj3 adj4 entryAccess exitAccess with
      ⟨k,hplan,hcost⟩
  rw [hpSet,hqSet] at hplan
  have hqcost : cost d q≤o₂ := by simpa [q,reverse_cost d symm] using hqc
  have hse : surcharge z p=(if a z then 0 else 2) := by
    unfold surcharge
    change (if holeSet (src p) z then 0 else 2) = _
    rw [hpSet]
  have hsf : surcharge z q=(if b z then 0 else 2) := by
    unfold surcharge
    change (if holeSet (src q) z then 0 else 2) = _
    rw [hqSet]
  rw [hse,hsf] at hcost
  exact ⟨k,hplan,by omega⟩

theorem replace_actual_critical
    (diag : ∀ a, d a a=0)
    (triangle : ∀ a b c, d a c≤d a b+d b c)
    (symm : ∀ a b, d a b=d b a)
    (P Z : Nat→Prop) (p0 v z q0 A B : Nat)
    (a b : Holes) (mid : World) (o₁ o₂ c₁ c₂ : Nat)
    (first : Counted d avoid adj o₁ c₁ ⟨p0,a⟩ mid)
    (second : Counted d avoid adj o₂ c₂ mid ⟨q0,b⟩)
    (E : List Nat) (hE : E.Nodup) (eSet : holeSet E=a)
    (geo : Geometry P Z p0 z q0 avoid)
    (ha : a A=true) (hb : b B=true) (hz : mid.holes z=true)
    (haZ : ¬Z A) (hbZ : ¬Z B)
    (ha2 : d A z≤2) (hb2 : d B z=2)
    (hnearA : ∀ x, ¬Z x → d x A≤d x z)
    (hnearB : ∀ x, ¬Z x → d x B≤d x z)
    (entryP : a p0=true) (entryV : a v=true)
    (exitQ : b q0=true) (exitV : b v=true)
    (hnv : ¬Z v) (hpA : p0≠A) (hvA : v≠A)
    (hqB : q0≠B) (hvB : v≠B)
    (adj1 : adj p0 v) (adj2 : adj v z) (adj3 : adj z v) (adj4 : adj v q0)
    (entryAccess : ∀ x, (Z x∨x=A) → x≠p0 ∧ z≠p0 ∧ avoid p0 x z)
    (exitAccess : ∀ x, (Z x∨x=B) → x≠q0 ∧ z≠q0 ∧ avoid q0 z x) :
    (∃ k, Plan d avoid adj k ⟨p0,a⟩ ⟨q0,b⟩ ∧
      k ≤ o₁+o₂+4+(if a z then 0 else 2)) ∨
    (∃ k, Plan d avoid adj k ⟨p0,a⟩ ⟨q0,shift b (B,z)⟩ ∧
      k ≤ o₁+o₂+4+(if a z then 0 else 2) ∧ b B=true ∧ b z=false) := by
  rcases matching_of_plan diag triangle first E hE eSet with
    ⟨M,p,hM,mSet,hps,hpt,hpc⟩
  rcases matching_of_plan diag triangle second M hM mSet with
    ⟨F,forward,hF,fSet,hqs,hqt,hqc⟩
  let q := reverseMatch forward
  have hqS : (src q).Perm F := by simpa [q,reverse_src] using hqt
  have hqT : (dst q).Perm M := by simpa [q,reverse_dst] using hqs
  have hpSet := (holeSet_perm hps).trans eSet
  have hmSet := (holeSet_perm hpt).trans mSet
  have hqSet := (holeSet_perm hqS).trans fSet
  have ha' : A∈src p := (holeSet_true _ _).mp (by rw [hpSet];exact ha)
  have hb' : B∈src q := (holeSet_true _ _).mp (by rw [hqSet];exact hb)
  have hz' : z∈dst p := (holeSet_true _ _).mp (by rw [hmSet];exact hz)
  have ep' : p0∈src p := (holeSet_true _ _).mp (by rw [hpSet];exact entryP)
  have ev' : v∈src p := (holeSet_true _ _).mp (by rw [hpSet];exact entryV)
  have fq' : q0∈src q := (holeSet_true _ _).mp (by rw [hqSet];exact exitQ)
  have fv' : v∈src q := (holeSet_true _ _).mp (by rw [hqSet];exact exitV)
  have hcrit := critical_local_replacement diag triangle symm P Z p0 v z q0 A B p q geo
    ha' hb' hz' (hpt.trans hqT.symm)
    (hps.nodup_iff.mpr hE) (hqS.nodup_iff.mpr hF)
    haZ hbZ ha2 hb2 hnearA hnearB ep' ev' fq' fv'
    hnv hpA hvA hqB hvB adj1 adj2 adj3 adj4 entryAccess exitAccess
  have hqcost : cost d q≤o₂ := by simpa [q,reverse_cost d symm] using hqc
  have hse : surcharge z p=(if a z then 0 else 2) := by
    unfold surcharge
    change (if holeSet (src p) z then 0 else 2) = _
    rw [hpSet]
  rcases hcrit with ⟨k,hplan,hcost⟩|⟨k,hplan,hcost,hb1,hb0⟩
  · rw [hpSet,hqSet] at hplan
    rw [hse] at hcost
    exact .inl ⟨k,hplan,by omega⟩
  · rw [hpSet,hqSet] at hplan
    rw [hse] at hcost
    rw [hqSet] at hb1 hb0
    exact .inr ⟨k,hplan,by omega,hb1,hb0⟩


#print axioms replace_actual_critical
#print axioms matching_of_plan
#print axioms replace_actual_loop

-- Full generic cost comparison for an already-constructed local
-- replacement. If the old robot loop uses at least the replacement's
-- four robot steps plus the actual preparation surcharges, replacement is
-- no more expensive; strict inequality in the crossing budget is strict
-- improvement, irrespective of unchanged obstacle-matching costs.
theorem local_cost_comparison (oldObs oldRobot e₁ e₂ newTotal : Nat)
    (h : newTotal≤oldObs+4+e₁+e₂)
    (hrobot : 4+e₁+e₂≤oldRobot) : newTotal≤oldObs+oldRobot := by omega

theorem long_loop_suffices (oldObs d e₁ e₂ newTotal : Nat)
    (hd : 3≤d) (h1 : e₁≤2) (h2 : e₂≤2)
    (h : newTotal≤oldObs+4+e₁+e₂) :
    newTotal≤oldObs+2*d+2 := by omega

end P2775Actual
