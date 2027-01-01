import AFProbe
namespace P2775Temporal.AFBridge
open Scan
def key (v : State) := v.a+v.l
def Middle (v : State) := 2≤v.a ∧ 3≤v.l
def Station (r : Layer) := 1≤r.canStop ∧ r.terminal=false

def addStop (p : Pick) : Pick := {p with stop:=1, y:=p.y+1}

theorem middle_replace {u v : State} {r : Layer} {rs : List Layer} {n : Int}
    (hu : Valid u) (hm : Middle u) (hv : Middle v) (hk : key u=key v)
    (hb : u.b=v.b) (hs : Station r) (run : GreedyRun v (r::rs) n) :
    ∃ m≤n+4, GreedyRun u (r::rs) m := by
  cases run with
  | @cons t row p tail n legal rest =>
    have ub := hu.2.2
    have va := hm.1
    have wa := hv.1
    have vl := hv.2
    have bit := legal.bit
    have y := legal.release
    have gx : greedy r v p= (if p.stop=1 ∧ p.m>0 ∧ v.b<(r.realHole.toNat:Int)+p.m then 1 else 1+(p.stop:Int)) := by
      unfold greedy
      simp only [Int.min_def]
      repeat' first | omega | split
    by_cases st : p.stop=1
    · have gx' : greedy r u p=greedy r v p := by
        rw [gx]
        unfold greedy
        simp only [Int.min_def]
        repeat' first | omega | split
      have lu := greedy_legal (legal_copy legal hu)
      have eo : out r u p (greedy r u p)=out r v p (greedy r v p) := by
        rw [gx']
        simp [out,balance,st,hb,key] at hk ⊢
        omega
      refine ⟨_,?_,GreedyRun.cons lu (eo ▸ rest)⟩
      rw [eo,gx']
      omega
    · have zero : p.stop=0 := by omega
      have xx : greedy r v p=1 := by simp [gx,zero]
      let q := addStop p
      have lq : LegalAF r u q 2 := by
        have cap := legal.capacity
        have give := legal.give
        have s := hs.1
        have t := hs.2
        refine ⟨hu,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals simp [q,addStop,zero] at *
        all_goals first | omega | exact t
      have eq : balance r u q 2=balance r v p (greedy r v p) := by
        simp [q,addStop,balance,zero,xx,hb] <;> omega
      have dom : Dom (out r u q 2) (out r v p (greedy r v p)) := by
        refine ⟨?_,?_,?_⟩
        · simp [out,eq]
        · simp [out,q,addStop,zero]
          omega
        · rw [out_net,out_net]
          simp [net,key,q,addStop,hb,zero] at hk ⊢
          omega
      have cost : (fee r q 2 : Int) ≤ (fee r p (greedy r v p) : Int)+4 := by
        simp [fee,q,addStop,zero,xx]
        split <;> omega
      obtain ⟨m,le,g⟩ := greedy_complete (greedy_sound rest) (out_valid lq) dom
      have cc := dom_cut dom
      have run' : Run u (r::rs) ((fee r q 2:Int)+cut (out r u q 2)+m) :=
        .cons lq (greedy_sound g)
      obtain ⟨z,hz,gz⟩ := (greedy_budget_iff hu ((fee r q 2:Int)+cut (out r u q 2)+m)).mp ⟨_,by omega,run'⟩
      exact ⟨z,by omega,gz⟩
#print axioms middle_replace
theorem boundary_witness {r : Layer} {v : State} {p : Pick}
    (g : LegalAF r v p (greedy r v p)) (hs : Station r)
    (hm : Middle (out r v p (greedy r v p))) :
    ∃ q, LegalAF r v q (greedy r v q) ∧
      (out r v q (greedy r v q)).b=(out r v p (greedy r v p)).b ∧
      key (out r v q (greedy r v q))=key (out r v p (greedy r v p)) ∧
      (out r v q (greedy r v q)).l≤2 ∧
      (fee r q (greedy r v q) : Int) ≤ (fee r p (greedy r v p):Int)+4 := by
  have bit := g.bit
  have hy := g.release
  have cap := g.capacity
  have give := g.give
  have ha := g.valid.1
  have hmid := hm.2
  have hma := hm.1
  have zero : p.stop=0 := by
    by_cases h : p.stop=1
    · simp [out,h] at hmid
      omega
    · omega
  have gx : greedy r v p=min v.a 1 := by simp [greedy,zero]
  let q := addStop p
  let x := min v.a 2
  have lq : LegalAF r v q x := by
    have s := hs.1
    have t := hs.2
    refine ⟨g.valid,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [q,x,addStop,zero,Int.min_def] at *
    all_goals repeat' first | omega | exact t | split
  have same : out r v q (greedy r v q)=out r v q x := by
    simp [out,balance,greedy,q,x,addStop,Int.min_def,Int.max_def]
    repeat' first | omega | split
  refine ⟨q,greedy_legal lq,?_,?_,?_,?_⟩
  · rw [same]
    simp only [out,gx,balance,zero] at hma
    simp [out,q,x,gx,balance,addStop,zero,Int.min_def,Int.max_def] at hma ⊢
    repeat' first | omega | split
  · rw [same]
    have h : (out r v q x).b=(out r v p (greedy r v p)).b := by
      simp only [out,gx,balance,zero] at hma
      simp [out,q,x,gx,balance,addStop,zero,Int.min_def,Int.max_def] at hma ⊢
      repeat' first | omega | split
    have nt : net (out r v q x)=net (out r v p (greedy r v p)) := by
      rw [out_net,out_net]
      simp [q,addStop,zero]
      omega
    unfold net at nt
    unfold key
    omega
  · rw [same]
    simp [out,q,addStop,zero]
    omega
  · have hx : greedy r v q≤x := by
      simp [greedy,q,x,addStop,Int.min_def]
      repeat' first | omega | split
    have le := fee_mono (r:=r) (p:=q) hx
    have c : (fee r q x:Int) ≤ (fee r p (greedy r v p):Int)+4 := by
      simp [fee,q,addStop,zero,x,gx]
      repeat' first | omega | split
    omega
#print axioms boundary_witness

structure Label where
  v : State
  c : Int

def slot (t : Label) : Int :=
  if t.v.a≤1 then t.v.a else if t.v.l≤2 then 2+t.v.l else 5+t.c%4

def CompKey (u v : Label) := key u.v=key v.v ∧ u.v.b=v.v.b ∧ slot u=slot v

def Better (u v : Label) := u.c<v.c ∨ (u.c=v.c ∧ v.v.a≤u.v.a)

theorem slot_bounds {t : Label} (h : Valid t.v) : 0≤slot t ∧ slot t<9 := by
  obtain ⟨a,l,b⟩ := h
  have m : 0≤t.c%4 := Int.emod_nonneg _ (by decide)
  have n : t.c%4<4 := Int.emod_lt_of_pos _ (by decide)
  unfold slot
  repeat' first | omega | split

theorem slot_same_or_gap {u v : Label}
    (hu : Valid u.v) (hv : Valid v.v) (hk : CompKey u v) (h : Better u v) :
    (Dom u.v v.v ∧ u.c≤v.c) ∨
    (Middle u.v ∧ Middle v.v ∧ u.c+4≤v.c) := by
  obtain ⟨a,l,b⟩ := hu
  obtain ⟨a',l',b'⟩ := hv
  obtain ⟨k,e,s⟩ := hk
  have ru : 0≤u.c%4 := Int.emod_nonneg _ (by decide)
  have rv : 0≤v.c%4 := Int.emod_nonneg _ (by decide)
  have su : u.c%4<4 := Int.emod_lt_of_pos _ (by decide)
  have sv : v.c%4<4 := Int.emod_lt_of_pos _ (by decide)
  unfold slot at s
  unfold key at k
  unfold Better at h
  unfold Dom net Middle
  repeat' first | omega | split at s | cases h

theorem slot_station {u v : Label} {r : Layer} {rs : List Layer} {n : Int}
    (hu : Valid u.v) (hv : Valid v.v) (hk : CompKey u v) (h : Better u v)
    (hs : Station r) (g : GreedyRun v.v (r::rs) n) :
    ∃ m, GreedyRun u.v (r::rs) m ∧ u.c+m≤v.c+n := by
  rcases slot_same_or_gap hu hv hk h with ⟨d,hc⟩ | ⟨hm,hm',hc⟩
  · obtain ⟨m,le,g'⟩ := greedy_complete (greedy_sound g) hu d
    exact ⟨m,g',by omega⟩
  · obtain ⟨m,le,g'⟩ := middle_replace hu hm hm' hk.1 hk.2.1 hs g
    exact ⟨m,g',by omega⟩

theorem slot_terminal {u v : Label} {r : Layer} {n : Int}
    (hu : Valid u.v) (hv : Valid v.v) (hk : CompKey u v) (h : Better u v)
    (hs : r.terminal=true) (g : GreedyRun v.v [r] n) :
    ∃ m, GreedyRun u.v [r] m ∧ u.c+m≤v.c+n := by
  rcases slot_same_or_gap hu hv hk h with ⟨d,hc⟩ | ⟨hm,hm',hc⟩
  · obtain ⟨m,le,g'⟩ := greedy_complete (greedy_sound g) hu d
    exact ⟨m,g',by omega⟩
  · cases g with
    | @cons t row p tail n legal rest =>
      have st := (legal.last hs).1
      have y := (legal.last hs).2
      have l := hm'.2
      cases rest with
      | nil fin =>
        have f := fin.2.1
        simp [out,st,y] at f
        omega

#print axioms slot_bounds
#print axioms slot_same_or_gap
#print axioms slot_station
#print axioms slot_terminal
def StepLabel (r : Layer) (u v : Label) : Prop :=
  ∃ p, LegalAF r u.v p (greedy r u.v p) ∧
    v.v=out r u.v p (greedy r u.v p) ∧
    v.c=u.c+(fee r p (greedy r u.v p):Int)+cut v.v

theorem slot_after_station {u v pre : Label} {r : Layer} {rs : List Layer} {n : Int}
    (hu : Valid u.v) (hv : Valid v.v) (hk : CompKey u v) (h : Better u v)
    (hs : Station r) (step : StepLabel r pre u) (g : GreedyRun v.v rs n) :
    ∃ w m, (w=u ∨ (StepLabel r pre w ∧ w.v.l≤2)) ∧
      key w.v=key v.v ∧ w.v.b=v.v.b ∧
      GreedyRun w.v rs m ∧ w.c+m≤v.c+n := by
  rcases slot_same_or_gap hu hv hk h with ⟨d,hc⟩ | ⟨hm,hm',hc⟩
  · obtain ⟨m,le,g'⟩ := greedy_complete (greedy_sound g) hu d
    exact ⟨u,m,Or.inl rfl,hk.1,hk.2.1,g',by omega⟩
  · obtain ⟨p,lp,ev,ec⟩ := step
    rw [ev] at hm
    obtain ⟨q,lq,eb,ek,el,ef⟩ := boundary_witness lp hs hm
    let w := Label.mk (out r pre.v q (greedy r pre.v q))
      (pre.c+(fee r q (greedy r pre.v q):Int)+cut (out r pre.v q (greedy r pre.v q)))
    have v' := out_valid lq
    have kb : key w.v=key v.v := by
      change key (out r pre.v q (greedy r pre.v q))=key v.v
      rw [ek,←ev,hk.1]
    have bb : w.v.b=v.v.b := by
      change (out r pre.v q (greedy r pre.v q)).b=v.v.b
      rw [eb,←ev,hk.2.1]
    have d : Dom w.v v.v := by
      refine ⟨by omega,?_,?_⟩
      · change (out r pre.v q (greedy r pre.v q)).l≤v.v.l
        have l := hm'.2
        omega
      · unfold net
        unfold key at kb
        omega
    have d' : Dom w.v u.v := by
      have hb := hk.2.1
      have hkey := hk.1
      refine ⟨by omega,?_,?_⟩
      · change (out r pre.v q (greedy r pre.v q)).l≤u.v.l
        rw [ev]
        have l := hm.2
        omega
      · unfold net
        unfold key at kb hkey
        omega
    have cd := dom_cut d'
    have wc : w.c≤u.c+4 := by
      change pre.c+(fee r q (greedy r pre.v q):Int)+cut w.v≤u.c+4
      omega
    obtain ⟨m,le,g'⟩ := greedy_complete (greedy_sound g) v' d
    have ss : StepLabel r pre w := ⟨q,lq,rfl,rfl⟩
    exact ⟨w,m,Or.inr ⟨ss,el⟩,kb,bb,g',by omega⟩
#print axioms slot_after_station
end P2775Temporal.AFBridge
