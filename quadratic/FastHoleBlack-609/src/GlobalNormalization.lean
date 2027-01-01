import TraceReplacement
import Discrepancy
import TrajectoryGrammar

namespace P2775Global
open P2775Staged P2775Trace

variable {d : Nat→Nat→Nat} {avoid : Nat→Nat→Nat→Prop} {adj : Nat→Nat→Prop}

-- An optimal plan minimizes total unit steps, and among equal totals
-- minimizes robot steps. Its final obstacle configuration is free.
def Optimal (d : Nat→Nat→Nat) (avoid : Nat→Nat→Nat→Prop) (adj : Nat→Nat→Prop)
    (s : World) (target : Nat) (o : Nat) (l : List Nat) : Prop :=
  ∀ (t : World) (p : Nat) (m : List Nat), t.robot=target →
    Trace d avoid adj p m s t →
    o+l.length ≤ p+m.length ∧
    (o+l.length=p+m.length → l.length≤m.length)

theorem optimal_suffix {o p l m s q t}
    (pre : Trace d avoid adj o l s q)
    (post : Trace d avoid adj p m q t)
    (h : Optimal d avoid adj s t.robot (o+p) (l++m)) :
    Optimal d avoid adj q t.robot p m := by
  intro t' p' m' goal alt
  have hh := h t' (o+p') (l++m') goal (pre.append alt)
  simp only [List.length_append] at hh
  exact ⟨by omega,fun eq=>by have := hh.2 (by omega); omega⟩

theorem no_shorter_block {o p r l m n s a b t}
    (pre : Trace d avoid adj o l s a)
    (post : Trace d avoid adj r n b t)
    (opt : Optimal d avoid adj s t.robot (o+p+r) (l++m++n))
    {c w} (replacement : Trace d avoid adj c w a b)
    (short : w.length<m.length)
    (cost : c+w.length≤p+m.length) : False := by
  have hh := opt t (o+c+r) (l++w++n) rfl ((pre.append replacement).append post)
  simp only [List.length_append] at hh
  have eq : o+p+r+(l.length+m.length+n.length)=o+c+r+(l.length+w.length+n.length) := by omega
  have := hh.2 eq
  omega

-- A hsuffix whose robot avoids a region can be simulated with exactly
-- the same robot trace, not merely the same terminal robot position.
theorem simulate_trace
    {inside : Nat→Prop} {dep : Nat→Nat}
    (metrics : ∀ r, ¬inside r → P2775Discrepancy.RegionMetric inside dep d (avoid r))
    (endpoints : ∀ r u v, avoid r u v → u≠r ∧ v≠r)
    {o l s t} (h : Trace d avoid adj o l s t)
    (outside : ∀ x∈s.robot::l, ¬inside x) :
    ∀ {b : Holes} {credit : Nat}, P2775Discrepancy.Relate inside dep s.holes b credit →
      ∃ w cost credit', Trace d avoid adj cost l ⟨s.robot,b⟩ w ∧
        cost+credit'=o+credit ∧ w.robot=t.robot ∧
        P2775Discrepancy.Relate inside dep t.holes w.holes credit' := by
  induction h with
  | nil w =>
    intro b credit hr
    exact ⟨⟨w.robot,b⟩,0,credit,.nil _,by omega,rfl,hr⟩
  | @exchange r a e o l w hne h1 h2 hu hv hav tail ih =>
    intro b credit hr
    have hout : ¬inside r := outside r (by simp)
    have hlegal : P2775Discrepancy.LegalMove (avoid r) a e.1 e.2 := ⟨hne,hav,hu,hv⟩
    rcases P2775Discrepancy.simulate_step inside dep d (avoid r) (metrics r hout) hr hlegal with
      ⟨b',k,c',ha,hk,hrel'⟩
    have he : P2775Discrepancy.shift a e.1 e.2 = P2775Staged.shift a e := by rfl
    rw [he] at hrel'
    rcases ih outside hrel' with ⟨w',cost,c'',hp,hc,hrobot,hfinal⟩
    rcases ha with ⟨hb,hk0⟩ | ⟨x,y,hxy,hb,hkd⟩
    · subst b'
      subst k
      exact ⟨w',cost,c'',hp,by omega,hrobot,hfinal⟩
    · subst b'
      subst k
      rcases hxy with ⟨hxy,hpath,hx,hy⟩
      have hh := endpoints r x y hpath
      exact ⟨w',d x y+cost,c'',.exchange (e:=(x,y)) hxy hh.1 hh.2 hx hy hpath hp,
        by omega,hrobot,hfinal⟩
  | @robot r v a o l w hedge h1 h2 tail ih =>
    intro b credit hr
    have hout : ¬inside r := outside r (by simp)
    have hvout : ¬inside v := outside v (by simp)
    have h1' : b r=true := (P2775Discrepancy.agree_outside inside dep hr hout).symm.trans h1
    have h2' : b v=true := (P2775Discrepancy.agree_outside inside dep hr hvout).symm.trans h2
    have sub : ∀ x∈v::l, ¬inside x := fun x hx => outside x (by simp [hx])
    rcases ih sub hr with ⟨w',cost,c',hp,hc,hrobot,hfinal⟩
    exact ⟨w',cost,c',.robot hedge h1' h2' hp,hc,hrobot,hfinal⟩

theorem equal_depth_trace
    {inside : Nat→Prop} {dep : Nat→Nat}
    (metrics : ∀ r, ¬inside r → P2775Discrepancy.RegionMetric inside dep d (avoid r))
    (endpoints : ∀ r u v, avoid r u v → u≠r ∧ v≠r)
    {o l s t i j} (h : Trace d avoid adj o l s t)
    (outside : ∀ x∈s.robot::l, ¬inside x)
    (hi : inside i) (hj : inside j) (hne : i≠j)
    (h1 : s.holes i=true) (h2 : s.holes j=false) (hd : dep i=dep j) :
    ∃ w cost, Trace d avoid adj cost l ⟨s.robot,shift s.holes (i,j)⟩ w ∧
        cost≤o ∧ w.robot=t.robot := by
  have hr : P2775Discrepancy.Relate inside dep s.holes (shift s.holes (i,j)) 0 :=
    .inr ⟨i,j,hi,hj,hne,h1,h2,rfl,by simp [P2775Discrepancy.gap,hd]⟩
  rcases simulate_trace metrics endpoints h outside hr with ⟨w,cost,cr,hp,hc,hrobot,hfinal⟩
  exact ⟨w,cost,hp,by omega,hrobot⟩

theorem no_shorter_critical_block
    {inside : Nat→Prop} {dep : Nat→Nat}
    (metrics : ∀ r, ¬inside r → P2775Discrepancy.RegionMetric inside dep d (avoid r))
    (endpoints : ∀ r u v, avoid r u v → u≠r ∧ v≠r)
    {o p r l m n s a b t i j}
    (pre : Trace d avoid adj o l s a)
    (post : Trace d avoid adj r n b t)
    (opt : Optimal d avoid adj s t.robot (o+p+r) (l++m++n))
    (outside : ∀ x∈b.robot::n, ¬inside x)
    (hi : inside i) (hj : inside j) (hd : dep i=dep j)
    {c w}
    (replacement : (Trace d avoid adj c w a b) ∨
      (Trace d avoid adj c w a ⟨b.robot,shift b.holes (i,j)⟩ ∧ b.holes i=true ∧ b.holes j=false))
    (short : w.length<m.length)
    (cost : c+w.length≤p+m.length) : False := by
  rcases replacement with h|⟨h,h1,h2⟩
  · exact no_shorter_block pre post opt h short cost
  · have hne : i≠j := by intro eq; rw [eq,h2] at h1; contradiction
    rcases equal_depth_trace metrics endpoints post outside hi hj hne h1 h2 hd with ⟨t',r',hp,hc,ht⟩
    have hh := opt t' (o+c+r') (l++w++n) ht ((pre.append h).append hp)
    simp only [List.length_append] at hh
    have eq : o+p+r+(l.length+m.length+n.length)=o+c+r'+(l.length+w.length+n.length) := by omega
    have := hh.2 eq
    omega

#print axioms optimal_suffix
#print axioms no_shorter_block
#print axioms equal_depth_trace
#print axioms no_shorter_critical_block

open P2775Grammar

theorem trace_walk {o l s t} (h : Trace d avoid adj o l s t) :
    Walk adj s.robot l t.robot := by
  induction h with
  | nil w => exact .nil _
  | exchange h0 h1 h2 h3 h4 h5 tail ih => exact ih
  | robot hedge h1 h2 tail ih => exact .cons hedge ih

theorem trace_first {o v l s t} (h : Trace d avoid adj o (v::l) s t) :
    adj s.robot v ∧ ∃ q i j, i+j=o ∧ q.robot=v ∧
      Trace d avoid adj i [v] s q ∧ Trace d avoid adj j l q t := by
  have h' : Trace d avoid adj o ([v]++l) s t := h
  rcases h'.split with ⟨q,i,j,hs,hp,hq⟩
  have w := trace_walk hp
  cases w with
  | cons h1 h2 =>
    cases h2
    exact ⟨h1,q,i,j,hs,rfl,hp,hq⟩

-- Three precise obligations, separated from induction: eliminating
-- a triple crossing, a different-child nontrivial excursion, and the
-- same-child preliminary probe. These are NOT axioms or asserted
-- geometry theorems. The caller must supply the actual local proofs.
def ExcludeBad (par : Nat→Nat) (target : Nat) : Prop :=
  ∀ (s t : World) (o : Nat) (v : Nat) (l : List Nat),
    t.robot=target → Trace d avoid adj o (v::l) s t →
    Optimal d avoid adj s target o (v::l) →
    BadExtension par target s.robot v (v::l) → False

theorem canonical_from_local_exclusions
    (par : Nat→Nat) (target : Nat)
    (edges : ∀ a b, adj a b → Child par target a b ∨ Child par target b a)
    (exclude : ExcludeBad (d:=d) (avoid:=avoid) (adj:=adj) par target)
    {o l s t} (h : Trace d avoid adj o l s t)
    (goal : t.robot=target)
    (opt : Optimal d avoid adj s target o l) :
    Canonical par target s.robot l := by
  induction l generalizing o s t with
  | nil =>
    have w := (trace_walk h).end_mem
    have eq : t.robot=s.robot := by simpa using w
    rw [←eq,goal]
    exact .straight .stop
  | cons v l ih =>
    have hs : s.robot≠target := by
      intro ht
      have hh := opt s 0 [] ht (.nil _)
      simp at hh
    rcases trace_first h with ⟨edge,q,i,j,hsum,hq,hpre,hpost⟩
    have opt' : Optimal d avoid adj s t.robot (i+j) ([v]++l) := by
      simpa [hsum,goal] using opt
    have suf := optimal_suffix hpre hpost opt'
    have suf' : Optimal d avoid adj q target j l := by simpa [goal] using suf
    have can := ih hpost goal suf'
    rw [hq] at can
    have decision := edges s.robot v edge
    rcases decision with hdown|hup
    · rcases extend_down par target hs hdown can with good|bad
      · exact good
      · exact False.elim (exclude s t o v l goal h opt bad)
    · rcases extend_up par target hup can with good|bad
      · exact good
      · exact False.elim (exclude s t o v l goal h opt bad)

#print axioms trace_first
#print axioms canonical_from_local_exclusions

-- Once a loop has been delimited by the normalized entrance and exit
-- straight segments, its arithmetic budget suffices for the
-- contradiction. This theorem separates that geometric extraction
-- step from the fully verified obstacle transport and lexicographic
-- comparison.
theorem reject_full_loop
    {o p r pre old post s a b t}
    (hprefix : Trace d avoid adj o pre s a)
    (hsuffix : Trace d avoid adj r post b t)
    (opt : Optimal d avoid adj s t.robot (o+p+r) (pre++old++post))
    (ins outs : List Nat) (z v : Nat)
    (number : Nat)
    (entryFee exitFee : Nat)
    (oldLength : old.length=ins.length+number+outs.length)
    (short : 2<number)
    (budget : 2+entryFee+exitFee≤number)
    (replacement : ∃ c, Trace d avoid adj c (ins++[z,v]++outs) a b ∧
      c≤p+entryFee+exitFee) : False := by
  rcases replacement with ⟨c,h,hc⟩
  apply no_shorter_block hprefix hsuffix opt h
  · simp only [List.length_append,List.length_cons,List.length_nil]; omega
  · simp only [List.length_append,List.length_cons,List.length_nil]; omega

theorem reject_critical_loop
    {inside : Nat→Prop} {dep : Nat→Nat}
    (metrics : ∀ r, ¬inside r → P2775Discrepancy.RegionMetric inside dep d (avoid r))
    (endpoints : ∀ r u v, avoid r u v → u≠r ∧ v≠r)
    {o p r pre old post s a b t i z}
    (hprefix : Trace d avoid adj o pre s a)
    (hsuffix : Trace d avoid adj r post b t)
    (opt : Optimal d avoid adj s t.robot (o+p+r) (pre++old++post))
    (outside : ∀ x∈b.robot::post, ¬inside x)
    (hi : inside i) (hz : inside z) (hd : dep i=dep z)
    (ins outs : List Nat) (v : Nat)
    (number entryFee : Nat)
    (oldLength : old.length=ins.length+number+outs.length)
    (short : 2<number)
    (budget : 2+entryFee≤number)
    (replacement :
      (∃ c, Trace d avoid adj c (ins++[z,v]++outs) a b ∧ c≤p+entryFee) ∨
      (∃ c, Trace d avoid adj c (ins++[z,v]++outs) a ⟨b.robot,shift b.holes (i,z)⟩ ∧
        c≤p+entryFee ∧ b.holes i=true ∧ b.holes z=false)) : False := by
  rcases replacement with ⟨c,h,hc⟩|⟨c,h,hc,h1,h2⟩
  · apply no_shorter_critical_block metrics endpoints hprefix hsuffix opt outside hi hz hd (.inl h)
    · simp only [List.length_append,List.length_cons,List.length_nil]; omega
    · simp only [List.length_append,List.length_cons,List.length_nil]; omega
  · apply no_shorter_critical_block metrics endpoints hprefix hsuffix opt outside hi hz hd (.inr ⟨h,h1,h2⟩)
    · simp only [List.length_append,List.length_cons,List.length_nil]; omega
    · simp only [List.length_append,List.length_cons,List.length_nil]; omega

#print axioms reject_full_loop
#print axioms reject_critical_loop
end P2775Global
