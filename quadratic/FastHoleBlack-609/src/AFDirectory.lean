import AFNine
namespace P2775Temporal.AFBridge
open Scan

def sameKey (u v : Label) : Bool :=
  decide (key u.v=key v.v ∧ u.v.b=v.v.b ∧ slot u=slot v)

def prefer (u v : Label) : Bool :=
  decide (u.c<v.c ∨ (u.c=v.c ∧ v.v.a≤u.v.a))

def insert (v : Label) : List Label → List Label
  | [] => [v]
  | u::us => if sameKey u v then (if prefer u v then u else v)::us
             else u::insert v us

def compress (xs : List Label) : List Label :=
  xs.foldl (fun acc x=>insert x acc) []

theorem key_refl (u : Label) : CompKey u u := by simp [CompKey]
theorem key_trans {u v w : Label} (h : CompKey u v) (g : CompKey v w) : CompKey u w :=
  ⟨h.1.trans g.1,h.2.1.trans g.2.1,h.2.2.trans g.2.2⟩
theorem key_symm {u v : Label} (h : CompKey u v) : CompKey v u :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
theorem better_refl (u : Label) : Better u u := by simp [Better]
theorem better_trans {u v w : Label} (h : Better u v) (g : Better v w) : Better u w := by
  unfold Better at *
  omega
theorem better_other {u v : Label} (h : ¬Better u v) : Better v u := by
  unfold Better at *
  omega
theorem sameKey_spec (u v : Label) : sameKey u v=true ↔ CompKey u v := by
  simp [sameKey,CompKey]
theorem prefer_spec (u v : Label) : prefer u v=true ↔ Better u v := by simp [prefer,Better]

theorem insert_covered (v : Label) (xs : List Label) (w : Label)
    (h : w∈v::xs) : ∃ u∈insert v xs, CompKey u w ∧ Better u w := by
  induction xs with
  | nil =>
    simp at h
    subst w
    exact ⟨v,by simp [insert],key_refl v,better_refl v⟩
  | cons a as ih =>
    rcases List.mem_cons.mp h with e|h
    · subst w
      by_cases k : sameKey a v=true
      · by_cases p : prefer a v=true
        · exact ⟨a,by simp [insert,k,p],(sameKey_spec a v).mp k,(prefer_spec a v).mp p⟩
        · exact ⟨v,by simp [insert,k,p],key_refl v,better_refl v⟩
      · obtain ⟨u,mem,key,b⟩ := ih (by simp)
        exact ⟨u,by simp [insert,k,mem],key,b⟩
    · rcases List.mem_cons.mp h with e|h
      · subst w
        by_cases k : sameKey a v=true
        · by_cases p : prefer a v=true
          · exact ⟨a,by simp [insert,k,p],key_refl a,better_refl a⟩
          · exact ⟨v,by simp [insert,k,p],key_symm ((sameKey_spec a v).mp k),
              better_other (fun z=>p ((prefer_spec a v).mpr z))⟩
        · exact ⟨a,by simp [insert,k],key_refl a,better_refl a⟩
      · by_cases k : sameKey a v=true
        · exact ⟨w,by simp [insert,k,h],key_refl w,better_refl w⟩
        · obtain ⟨u,mem,key,b⟩ := ih (by simp [h])
          exact ⟨u,by simp [insert,k,mem],key,b⟩

theorem insert_sound (v : Label) (xs : List Label) (w : Label)
    (h : w∈insert v xs) : w∈v::xs := by
  induction xs with
  | nil => simpa [insert] using h
  | cons a as ih =>
    by_cases k : sameKey a v=true
    · by_cases p : prefer a v=true
      · simp [insert,k,p] at h
        simp [h]
      · simp [insert,k,p] at h
        rcases h with e|m
        · simp [e]
        · simp [m]
    · simp [insert,k] at h
      rcases h with e|m
      · simp [e]
      · have h' := ih m
        simpa [or_assoc,or_left_comm] using (Or.inr h' : w=a ∨ w∈v::as)

theorem fold_covered (xs acc : List Label) (v : Label)
    (h : v∈xs++acc) :
    ∃ u∈xs.foldl (fun acc x=>insert x acc) acc, CompKey u v ∧ Better u v := by
  induction xs generalizing acc v with
  | nil =>
    exact ⟨v,by simpa using h,key_refl v,better_refl v⟩
  | cons a as ih =>
    rcases List.mem_cons.mp h with e|h
    · subst v
      obtain ⟨u,mem,k,b⟩ := insert_covered a acc a (by simp)
      obtain ⟨w,m',k',b'⟩ := ih (insert a acc) u (by simp [mem])
      exact ⟨w,m',key_trans k' k,better_trans b' b⟩
    · rcases List.mem_append.mp h with h|h
      · exact ih (insert a acc) v (by simp [h])
      · obtain ⟨u,mem,k,b⟩ := insert_covered a acc v (by simp [h])
        obtain ⟨w,m',k',b'⟩ := ih (insert a acc) u (by simp [mem])
        exact ⟨w,m',key_trans k' k,better_trans b' b⟩

theorem fold_sound (xs acc : List Label) (v : Label)
    (h : v∈xs.foldl (fun acc x=>insert x acc) acc) : v∈xs++acc := by
  induction xs generalizing acc with
  | nil => simpa using h
  | cons a as ih =>
    have h' := ih (insert a acc) h
    rcases List.mem_append.mp h' with m|m
    · simp [m]
    · have mm := insert_sound a acc v m
      rcases List.mem_cons.mp mm with e|m
      · simp [e]
      · simp [m]

theorem compress_covered {xs : List Label} {v : Label} (h : v∈xs) :
    ∃ u∈compress xs, CompKey u v ∧ Better u v := fold_covered xs [] v (by simpa)

theorem compress_sound {xs : List Label} {v : Label} (h : v∈compress xs) :
    v∈xs := by simpa using fold_sound xs [] v h

#print axioms insert_covered
#print axioms insert_sound
#print axioms compress_covered
#print axioms compress_sound
def ListBudget (xs : List Label) (rs : List Layer) (B : Int) :=
  ∃ v∈xs, ∃ n, GreedyRun v.v rs n ∧ v.c+n≤B

theorem compress_station_iff {xs : List Label} {r : Layer} {rs : List Layer}
    (valid : ∀ v∈xs, Valid v.v) (hs : Station r) (B : Int) :
    ListBudget (compress xs) (r::rs) B ↔ ListBudget xs (r::rs) B := by
  constructor
  · rintro ⟨v,mem,n,g,le⟩
    exact ⟨v,compress_sound mem,n,g,le⟩
  · rintro ⟨v,mem,n,g,le⟩
    obtain ⟨u,m,k,b⟩ := compress_covered mem
    have uvalid := valid u (compress_sound m)
    obtain ⟨n',g',le'⟩ := slot_station uvalid (valid v mem) k b hs g
    exact ⟨u,m,n',g',by omega⟩

theorem compress_terminal_iff {xs : List Label} {r : Layer}
    (valid : ∀ v∈xs, Valid v.v) (hs : r.terminal=true) (B : Int) :
    ListBudget (compress xs) [r] B ↔ ListBudget xs [r] B := by
  constructor
  · rintro ⟨v,mem,n,g,le⟩
    exact ⟨v,compress_sound mem,n,g,le⟩
  · rintro ⟨v,mem,n,g,le⟩
    obtain ⟨u,m,k,b⟩ := compress_covered mem
    have uvalid := valid u (compress_sound m)
    obtain ⟨n',g',le'⟩ := slot_terminal uvalid (valid v mem) k b hs g
    exact ⟨u,m,n',g',by omega⟩

theorem boundary_same {u v : Label}
    (hu : Valid u.v) (hv : Valid v.v) (hk : CompKey u v) (h : Better u v)
    (w : v.v.l≤2) : Dom u.v v.v ∧ u.c≤v.c := by
  rcases slot_same_or_gap hu hv hk h with one|⟨hm,hm',hc⟩
  · exact one
  · have z := hm'.2
    omega

def FullStation (before after : List Label) (r : Layer) :=
  (∀ v∈after, ∃ u∈before, StepLabel r u v) ∧
  (∀ u∈before, ∀ v, StepLabel r u v → v∈after)

theorem compress_after_station_iff {before xs : List Label} {r : Layer} {rs : List Layer}
    (valid : ∀ v∈xs, Valid v.v) (hs : Station r)
    (full : FullStation before xs r) (B : Int) :
    ListBudget (compress xs) rs B ↔ ListBudget xs rs B := by
  constructor
  · rintro ⟨v,mem,n,g,le⟩
    exact ⟨v,compress_sound mem,n,g,le⟩
  · rintro ⟨v,mem,n,g,le⟩
    obtain ⟨u,m,k,b⟩ := compress_covered mem
    obtain ⟨p,pm,step⟩ := full.1 u (compress_sound m)
    obtain ⟨w,n',h,key,debt,g',le'⟩ := slot_after_station
      (valid u (compress_sound m)) (valid v mem) k b hs step g
    rcases h with e|⟨wstep,wl⟩
    · subst w
      exact ⟨u,m,n',g',by omega⟩
    · have wm := full.2 p pm w wstep
      obtain ⟨q,qm,qk,qb⟩ := compress_covered wm
      obtain ⟨d,c⟩ := boundary_same (valid q (compress_sound qm)) (valid w wm) qk qb wl
      obtain ⟨z,zle,zr⟩ := greedy_complete (greedy_sound g') (valid q (compress_sound qm)) d
      exact ⟨q,qm,z,zr,by omega⟩
#print axioms compress_station_iff
#print axioms compress_terminal_iff
#print axioms compress_after_station_iff
def DistinctKeys (xs : List Label) : Prop :=
  xs.Pairwise (fun a b=>¬CompKey a b)

theorem insert_unique (v : Label) (xs : List Label)
    (h : DistinctKeys xs) : DistinctKeys (insert v xs) := by
  induction xs with
  | nil => simp [insert,DistinctKeys]
  | cons a as ih =>
    have h' := List.pairwise_cons.mp h
    by_cases k : sameKey a v=true
    · by_cases p : prefer a v=true
      · simpa [insert,k,p] using h
      · simp only [insert,k,if_pos, p, if_false, Bool.false_eq_true, ↓reduceIte]
        apply List.pairwise_cons.mpr
        refine ⟨?_,h'.2⟩
        intro b bm hv
        exact h'.1 b bm (key_trans ((sameKey_spec a v).mp k) hv)
    · simp only [insert,k,if_false, Bool.false_eq_true, ↓reduceIte]
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih h'.2⟩
      intro b bm hab
      rcases List.mem_cons.mp (insert_sound v as b bm) with e|m
      · subst b
        exact k ((sameKey_spec a v).mpr hab)
      · exact h'.1 b m hab

theorem fold_unique (xs acc : List Label) (h : DistinctKeys acc) :
    DistinctKeys (xs.foldl (fun acc x=>insert x acc) acc) := by
  induction xs generalizing acc with
  | nil => exact h
  | cons a as ih => exact ih (insert a acc) (insert_unique a acc h)

theorem compress_unique (xs : List Label) : DistinctKeys (compress xs) :=
  fold_unique xs [] (by simp [DistinctKeys])

#print axioms compress_unique
end P2775Temporal.AFBridge
