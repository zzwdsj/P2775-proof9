import AFProjectKernel
namespace AFParkGreedy

-- Station coordinates are nonnegative integers; 0 is always a station.
def furthest : List Int→Int→Int
  | [],_=>0
  | p::ps,b=>max (if p≤b then p else 0) (furthest ps b)

theorem furthest_nonneg (P:List Int) (b:Int):0≤furthest P b := by
  induction P with
  | nil=>simp [furthest]
  | cons p ps ih=>simp only [furthest];omega

theorem furthest_le (P:List Int) (b:Int) (hb:0≤b):furthest P b≤b := by
  induction P with
  | nil=>exact hb
  | cons p ps ih=>simp only [furthest];split <;> omega

theorem furthest_max (P:List Int) (b p:Int) (hm:p∈P) (hp:p≤b):p≤furthest P b := by
  induction P with
  | nil=>simp at hm
  | cons q qs ih=>
    rcases List.mem_cons.mp hm with rfl|hm
    · simp [furthest,hp];omega
    · have h:=ih hm
      simp only [furthest];omega

theorem furthest_mem_or_zero (P:List Int) (b:Int):furthest P b=0∨furthest P b∈P := by
  induction P with
  | nil=>exact .inl rfl
  | cons p ps ih=>
    simp only [furthest]
    by_cases hp:p≤b
    · simp only [hp,if_true]
      by_cases h:p≤furthest ps b
      · rw [Int.max_eq_right h]
        rcases ih with e|m
        · exact .inl e
        · exact .inr (List.mem_cons.mpr (.inr m))
      · rw [Int.max_eq_left (by omega : furthest ps b≤p)]
        exact .inr (by simp)
    · simp only [hp,if_false,Int.max_eq_right (furthest_nonneg ps b)]
      rcases ih with e|m
      · exact .inl e
      · exact .inr (List.mem_cons.mpr (.inr m))

theorem furthest_mem (P:List Int) (b:Int) (h0:0∈P):furthest P b∈P := by
  rcases furthest_mem_or_zero P b with h|h
  · rwa [h]
  · exact h

theorem furthest_mono (P:List Int) {a b:Int} (h:a≤b)
    (hn:∀ p∈P,0≤p):furthest P a≤furthest P b := by
  induction P with
  | nil=>simp [furthest]
  | cons p ps ih=>
    have h0:=hn p (by simp)
    have htail:=ih (fun x hx=>hn x (by simp [hx]))
    simp only [furthest]
    by_cases hp:p≤a <;> by_cases hp':p≤b <;> simp [hp,hp'] <;> omega

-- Bounded station set, the actual prefix's last available station.
structure Stations where
  pos:List Int
  last:Int
  zero:0∈pos
  last_mem:last∈pos
  bounds:∀ p∈pos,0≤p∧p≤last

def first (S:Stations) (a:Int):Int:=furthest S.pos (a-2)
def next (S:Stations) (k p:Int):Int:=furthest S.pos (p+k-3)
-- index 0 means one parking, and later indices mean one more.
def g (S:Stations) (k a:Int):Nat→Int
  | 0=>first S a
  | j+1=>next S k (g S k a j)
def reach (S:Stations) (k a:Int):Nat→Int
  | 0=>a
  | j+1=>g S k a j+k-1

theorem g_mem (S:Stations) (k a:Int) (j:Nat):g S k a j∈S.pos := by
  cases j <;> apply furthest_mem <;> exact S.zero

theorem g_bound (S:Stations) (k a:Int) (j:Nat):0≤g S k a j∧g S k a j≤S.last:=
  S.bounds _ (g_mem S k a j)

theorem g_first_bound (S:Stations) (k a:Int) (ha:2≤a):g S k a 0≤a-2:=
  furthest_le S.pos (a-2) (by omega)

theorem g_next_bound (S:Stations) (k a:Int) (hk:3≤k) (j:Nat):
    g S k a (j+1)≤g S k a j+k-3 := by
  have h:0≤g S k a j:=(g_bound S k a j).1
  exact furthest_le _ _ (by omega)

theorem next_mono (S:Stations) (k p q:Int) (h:p≤q):
    next S k p≤next S k q :=
  furthest_mono S.pos (by omega) (fun x hx=>(S.bounds x hx).1)

theorem g_monotone (S:Stations) (k a:Int) (hk:3≤k) (j:Nat):
    g S k a j≤g S k a (j+1) :=
  furthest_max S.pos _ _ (g_mem S k a j) (by omega)

theorem g_a_mono (S:Stations) (k a b:Int) (hab:a≤b) (j:Nat):
    g S k a j≤g S k b j := by
  induction j with
  | zero=>exact furthest_mono S.pos (by omega) (fun x hx=>(S.bounds x hx).1)
  | succ j ih=>exact next_mono S k _ _ ih

-- One additional park at any entry a>=2 dominates the maximum possible
-- previous entry k-1. The first point 0 is legal.
theorem shifted_g (S:Stations) (k a:Int) (hk:3≤k) (ha:2≤a) (j:Nat):
    g S k (k-1) j≤g S k a (j+1) := by
  induction j with
  | zero=>
    have h0:0≤g S k a 0:=(g_bound S k a 0).1
    change furthest S.pos (k-1-2)≤furthest S.pos (g S k a 0+k-3)
    exact furthest_mono S.pos (by omega) (fun x hx=>(S.bounds x hx).1)
  | succ j ih=>exact next_mono S k _ _ ih

theorem shifted_reach (S:Stations) (k a:Int) (hk:3≤k) (ha:2≤a) (q:Nat):
    reach S k (k-1) q≤reach S k a (q+1) := by
  cases q with
  | zero=>have hh:0≤g S k a 0:=(g_bound S k a 0).1;change k-1≤g S k a 0+k-1;omega
  | succ q=>have hh:=shifted_g S k a hk ha q;change g S k (k-1) q+k-1≤g S k a (q+1)+k-1;omega

-- At last point, repeated symbolic greedy steps stay there; the real C++
-- list stops after the first occurrence instead.
theorem g_last_stable (S:Stations) (k a:Int) (hk:3≤k) (j:Nat)
    (h:g S k a j=S.last):g S k a (j+1)=S.last := by
  have h1:=g_monotone S k a hk j
  have h2:=(g_bound S k a (j+1)).2
  omega

-- Geometric property supplied by consecutive source-unit gaps.
def noBigGap (S:Stations) (k:Int):Prop:=
  ∀ p∈S.pos,p<S.last→∃ q∈S.pos,p<q∧q≤p+k-3

theorem g_strict_until_last (S:Stations) (k a:Int) (hgap:noBigGap S k) (j:Nat)
    (h:g S k a j<S.last):g S k a j<g S k a (j+1) := by
  obtain ⟨q,hq,hl,hu⟩:=hgap _ (g_mem S k a j) h
  have hh:=furthest_max S.pos _ _ hq hu
  change q≤g S k a (j+1) at hh
  omega

-- Two more parks suffice to hit the final station after any feasible
-- exit. Proof: if last within k-3, one; otherwise last exactly k-2
-- away and one intermediate station advances by at least one.
theorem two_more_to_last (S:Stations) (k a d:Int) (hk:4≤k)
    (hgap:noBigGap S k) (hend:S.last<d) (j:Nat)
    (hreach:d≤reach S k a (j+1)):
    g S k a (j+2)=S.last := by
  have h0:0≤g S k a j:=(g_bound S k a j).1
  have h1: g S k a j≤S.last:=(g_bound S k a j).2
  have h2:=g_monotone S k a (by omega) j
  have h3:=g_monotone S k a (by omega) (j+1)
  have h4:=(g_bound S k a (j+2)).2
  change g S k a (j+1)≤g S k a (j+2) at h3
  change d≤g S k a j+k-1 at hreach
  by_cases h:S.last≤g S k a j+k-3
  · have hm:=furthest_max S.pos _ _ S.last_mem h
    change S.last≤g S k a (j+1) at hm
    omega
  · have hp:g S k a j<S.last:=by omega
    have hm:=g_strict_until_last S k a hgap j hp
    have hfit:S.last≤g S k a (j+1)+k-3:=by omega
    have hh:=furthest_max S.pos _ _ S.last_mem hfit
    change S.last≤g S k a (j+2) at hh
    omega

-- If q parks from maximum initial availability can reach d, q+1 from
-- any allowed initial availability can reach, and q+3 reaches last.
theorem four_bound (S:Stations) (k a d:Int) (hk:4≤k) (ha:2≤a)
    (hgap:noBigGap S k) (hend:S.last<d) (q:Nat)
    (hq:d≤reach S k (k-1) q):
    d≤reach S k a (q+1)∧g S k a (q+2)=S.last := by
  have hh:=shifted_reach S k a (by omega) ha q
  have hr:d≤reach S k a (q+1):=by omega
  exact ⟨hr,two_more_to_last S k a d hk hgap hend q hr⟩
theorem g_mono_count (S:Stations) (k a:Int) (hk:3≤k) {i j:Nat} (h:i≤j):
    g S k a i≤g S k a j := by
  induction j with
  | zero=>
    have e:i=0:=by omega
    rw [e]
    exact Int.le_refl _
  | succ j ih=>
    by_cases he:i=j+1
    · simp [he]
    · exact Int.le_trans (ih (by omega)) (g_monotone S k a hk j)

theorem reach_a_mono (S:Stations) (k a b:Int) (h:a≤b) (r:Nat):
    reach S k a r≤reach S k b r := by
  cases r with
  | zero=>exact h
  | succ r=>have hh:=g_a_mono S k a b h r;change g S k a r+k-1≤g S k b r+k-1;omega

theorem reach_mono_count (S:Stations) (k a:Int) (hk:3≤k) (ha:a≤k-1)
    {i j:Nat} (h:i≤j):reach S k a i≤reach S k a j := by
  cases i with
  | zero=>
    cases j with
    | zero=>omega
    | succ j=>have hh:0≤g S k a j:=(g_bound S k a j).1;change a≤g S k a j+k-1;omega
  | succ i=>
    cases j with
    | zero=>omega
    | succ j=>have hh:=g_mono_count S k a hk (show i≤j by omega);change g S k a i+k-1≤g S k a j+k-1;omega

theorem least_exists_below (P:Nat→Prop) (r:Nat) (h:P r):
    ∃ q,q≤r∧P q∧∀ j<q,¬P j := by
  induction r using Nat.strongRecOn with
  | ind r ih=>
    classical
    by_cases he:∃ j<r,P j
    · obtain ⟨j,hj,hpj⟩:=he
      obtain ⟨q,hq,hpq,hmin⟩:=ih j hj hpj
      exact ⟨q,by omega,hpq,hmin⟩
    · exact ⟨r,by omega,h,fun j hj hp=>he ⟨j,hj,hp⟩⟩

def realCount (S:Stations) (k a:Int) (r:Nat):Prop :=
  match r with
  | 0=>True
  | 1=>True
  | j+2=>g S k a j<S.last

-- Compress any symbolic greedy path which repeats its last station.
theorem compress_real_count (S:Stations) (k a:Int) (hk:3≤k) (r:Nat):
    ∃ r',r'≤r∧realCount S k a r'∧reach S k a r'=reach S k a r := by
  induction r with
  | zero=>exact ⟨0,by omega,by simp [realCount],rfl⟩
  | succ r ih=>
    cases r with
    | zero=>exact ⟨1,by omega,by simp [realCount],rfl⟩
    | succ j=>
      by_cases he:g S k a j<S.last
      · exact ⟨j+2,by omega,he,rfl⟩
      · have h0:=(g_bound S k a j).2
        have h1:g S k a j=S.last:=by omega
        have hs:=g_last_stable S k a hk j h1
        obtain ⟨r',hr',hreal,heq⟩:=ih
        refine ⟨r',by omega,hreal,?_⟩
        rw [heq]
        change g S k a j+k-1=g S k a (j+1)+k-1
        rw [h1,hs]

-- Given a feasible old count, q is the smallest count reaching d from
-- maximum initial availability. A real (unrepeated) greedy candidate
-- in [q,q+3] dominates the old count in both park expense and reach.
theorem four_candidates (S:Stations) (k a d:Int) (hk:4≤k) (ha:2≤a) (hcap:a≤k-1)
    (hgap:noBigGap S k) (hend:S.last<d)
    (r:Nat) (hr:d≤reach S k a r)
    (q:Nat) (hq:d≤reach S k (k-1) q)
    (qmin:∀ j<q,¬d≤reach S k (k-1) j):
    ∃ j,q≤j∧j≤q+3∧j≤r∧realCount S k a j∧reach S k a r≤reach S k a j := by
  have hmax:=reach_a_mono S k a (k-1) hcap r
  have hqr:q≤r:=by
    by_cases hh:q≤r
    · exact hh
    · exact False.elim (qmin r (by omega) (by omega))
  let R:=min r (q+3)
  have hR:R≤r∧R≤q+3:=by dsimp [R];omega
  have hreach:reach S k a r≤reach S k a R:=by
    by_cases he:r≤q+3
    · have hR':R=r:=by dsimp [R];omega
      rw [hR']
      exact Int.le_refl _
    · have hR':R=q+3:=by dsimp [R];omega
      have hf:=(four_bound S k a d hk ha hgap hend q hq).2
      have hpos:r≠0:=by omega
      cases r with
      | zero=>contradiction
      | succ i=>
        have hbound:=(g_bound S k a i).2
        rw [hR']
        change g S k a i+k-1≤g S k a (q+2)+k-1
        rw [hf];omega
  obtain ⟨j,hj,hreal,hje⟩:=compress_real_count S k a (by omega) R
  have hfeas:d≤reach S k a j:=by omega
  have hqj:q≤j:=by
    by_cases hh:q≤j
    · exact hh
    · have he:=reach_a_mono S k a (k-1) hcap j
      exact False.elim (qmin j (by omega) (by omega))
  exact ⟨j,hqj,by omega,by omega,hreal,by omega⟩

-- The C++ constructor builds global sequences once, and options truncates
-- them to the last station before the query endpoint via min(end,...).
-- A query prefix contains all global station points up to its own last.
def IsPrefix (S G:Stations):Prop:=
  S.last∈G.pos ∧ ∀ p,p∈S.pos↔p∈G.pos∧p≤S.last

theorem prefix_furthest (S G:Stations) (h:IsPrefix S G) (b:Int) (hb:0≤b):
    furthest S.pos b=min S.last (furthest G.pos b) := by
  let y:=furthest G.pos b
  have hy:y∈G.pos:=furthest_mem G.pos b G.zero
  have hly:y≤b:=furthest_le G.pos b hb
  let x:=furthest S.pos b
  have hx:x∈S.pos:=furthest_mem S.pos b S.zero
  have hlx:x≤b:=furthest_le S.pos b hb
  obtain ⟨hxg,hxcap⟩:=(h.2 x).mp hx
  have hxy:x≤y:=furthest_max G.pos b x hxg hlx
  by_cases hyy:y≤S.last
  · have hm:y∈S.pos:=(h.2 y).mpr ⟨hy,hyy⟩
    have hyx:y≤x:=furthest_max S.pos b y hm hly
    change x=min S.last y
    omega
  · have hlast:S.last≤b:=by omega
    have hmax:S.last≤x:=furthest_max S.pos b S.last S.last_mem hlast
    change x=min S.last y
    omega

theorem prefix_g (S G:Stations) (h:IsPrefix S G) (k a:Int) (hk:3≤k) (ha:2≤a) (j:Nat):
    g S k a j=min S.last (g G k a j) := by
  induction j with
  | zero=>exact prefix_furthest S G h (a-2) (by omega)
  | succ j ih=>
    by_cases hp:g G k a j≤S.last
    · have he:g S k a j=g G k a j:=by omega
      change furthest S.pos (g S k a j+k-3)=min S.last (furthest G.pos (g G k a j+k-3))
      rw [he]
      exact prefix_furthest S G h _ (by have h0:=(g_bound G k a j).1;omega)
    · have he:g S k a j=S.last:=by omega
      have hs:=g_last_stable S k a hk j he
      have hg:=g_monotone G k a hk j
      change g S k a (j+1)=min S.last (g G k a (j+1))
      omega

theorem prefix_reach_iff (S G:Stations) (h:IsPrefix S G) (k a d:Int)
    (hk:3≤k) (ha:2≤a) (gap:d≤S.last+k-1) (j:Nat):
    d≤reach S k a j↔d≤reach G k a j := by
  cases j with
  | zero=>rfl
  | succ j=>
    have hh:=prefix_g S G h k a hk ha j
    change d≤g S k a j+k-1↔d≤g G k a j+k-1
    omega

end AFParkGreedy
#print axioms AFParkGreedy.furthest_nonneg
#print axioms AFParkGreedy.furthest_le
#print axioms AFParkGreedy.furthest_max
#print axioms AFParkGreedy.furthest_mem_or_zero
#print axioms AFParkGreedy.furthest_mem
#print axioms AFParkGreedy.furthest_mono
#print axioms AFParkGreedy.g_mem
#print axioms AFParkGreedy.g_bound
#print axioms AFParkGreedy.g_first_bound
#print axioms AFParkGreedy.g_next_bound
#print axioms AFParkGreedy.next_mono
#print axioms AFParkGreedy.g_monotone
#print axioms AFParkGreedy.g_a_mono
#print axioms AFParkGreedy.shifted_g
#print axioms AFParkGreedy.shifted_reach
#print axioms AFParkGreedy.g_last_stable
#print axioms AFParkGreedy.g_strict_until_last
#print axioms AFParkGreedy.two_more_to_last
#print axioms AFParkGreedy.four_bound

#print axioms AFParkGreedy.g_mono_count
#print axioms AFParkGreedy.reach_a_mono
#print axioms AFParkGreedy.reach_mono_count
#print axioms AFParkGreedy.least_exists_below
#print axioms AFParkGreedy.compress_real_count
#print axioms AFParkGreedy.four_candidates
#print axioms AFParkGreedy.prefix_furthest
#print axioms AFParkGreedy.prefix_g
#print axioms AFParkGreedy.prefix_reach_iff
