import RootedNormalization
namespace P2775Concrete
open P2775Tree P2775Staged P2775Trace P2775Global P2775Grammar

theorem walk_last {adj : Nat→Nat→Prop} {r l t} (h : Walk adj r l t) :
    (r::l).getLast?=some t := by
  induction h with
  | nil r => simp
  | @cons r v l t edge tail ih =>
    rw [List.getLast?_cons,ih]; rfl

theorem trace_last {d avoid adj o l s t} (h : Trace d avoid adj o l s t) :
    (s.robot::l).getLast?=some t.robot := walk_last (trace_walk h)

theorem trace_last_concat {d avoid adj o l s t z} (h : Trace d avoid adj o (l++[z]) s t) :
    t.robot=z := by
  have hh := trace_last h
  change ((s.robot::l)++[z]).getLast?=some t.robot at hh
  rw [List.getLast?_concat] at hh
  exact (Option.some.inj hh).symm

theorem split_at_free {T : CutTree} {o l w t z}
    (h : Primitive T o l w t) (free : w.holes w.robot=true)
    (hz : z∈w.robot::l) :
    ∃ mid i j p q, i+j=o ∧ l=p++q ∧
      Primitive T i p w mid ∧ Primitive T j q mid t ∧ mid.holes z=true := by
  rcases List.mem_cons.mp hz with he|he
  · exact ⟨w,0,o,[],l,by omega,rfl,.nil _,h,he.symm ▸ free⟩
  · rcases List.mem_iff_append.mp he with ⟨p,q,eq⟩
    rw [eq] at h
    have hh : Primitive T o ((p++[z])++q) w t := by simpa [List.append_assoc] using h
    rcases hh.split with ⟨mid,i,j,hs,hp,hq⟩
    have hmid := trace_last_concat hp
    have hfree := P2775BridgeTrace.end_free hp free
    exact ⟨mid,i,j,p++[z],q,hs,by simp [eq,List.append_assoc],hp,hq,hmid ▸ hfree⟩

theorem two_step_normalized {T : CutTree} {s v A o h t}
    (old : Primitive T o [v,A] ⟨s,h⟩ t)
    (hs : T.valid s) (hne : s≠A) (free : h s=true) :
    ∃ i j a, i+j=o ∧ t.robot=A ∧
      Primitive T i [] ⟨s,h⟩ ⟨s,a⟩ ∧
      Primitive T 0 [v,A] ⟨s,a⟩ ⟨A,a⟩ ∧
      Primitive T j [] ⟨A,a⟩ t ∧
      a s=true ∧ a v=true ∧ a A=true := by
  have hw := trace_walk old
  change Walk T.edge s [v,A] t.robot at hw
  have h1 : T.edge s v := (trace_first old).1
  have h2 : T.edge v A := by
    cases hw with
    | cons h tail => cases tail with | cons h' tail => exact h'
  have hlast : t.robot=A := trace_last_concat (l:=[v]) (z:=A) old
  have nd : (s::[v,A]).Nodup := by
    simp [CutTree.edge_ne h1,CutTree.edge_ne h2,hne]
  rcases straight_primitive old hs free nd with ⟨i,j,a,hsum,hp,hm,hq,hfree⟩
  rw [hlast] at hm hq
  exact ⟨i,j,a,hsum,hlast,hp,hm,hq,hfree _ (by simp),hfree _ (by simp),hfree _ (by simp)⟩

-- A normalized replacement window: entrance/exit each have their
-- three vertices simultaneously vacant, and the actual intermediate
-- trace contains a configuration with the chosen side vertex vacant.
structure Window (T : CutTree) (s v A B q z : Nat) (m rest : List Nat)
    (w t : World) (o : Nat) where
  a : Holes
  b : Holes
  mid : World
  preCost : Nat
  firstCost : Nat
  secondCost : Nat
  postCost : Nat
  before : List Nat
  after : List Nat
  sumCost : preCost+firstCost+secondCost+postCost=o
  splitTrace : m=before++after
  prefixPlan : Primitive T preCost [] w ⟨s,a⟩
  firstPlan : Primitive T firstCost ([v,A]++before) ⟨s,a⟩ mid
  secondPlan : Primitive T secondCost (after++[v,q]) mid ⟨q,b⟩
  suffixPlan : Primitive T postCost rest ⟨q,b⟩ t
  entrance : a s=true ∧ a v=true ∧ a A=true
  exit : b B=true ∧ b v=true ∧ b q=true
  witness : mid.holes z=true
  entryValid : ValidHoles T a
  exitValid : ValidHoles T b

theorem extract_window {T : CutTree} {s v A B q z o m rest h t}
    (old : Primitive T o ([v,A]++m++[v,q]++rest) ⟨s,h⟩ t)
    (hs : T.valid s) (valid : ValidHoles T h) (free : h s=true)
    (hneS : s≠A) (hneQ : B≠q)
    (lastB : (A::m).getLast?=some B)
    (hz : z∈A::m) :
    Nonempty (Window T s v A B q z m rest ⟨s,h⟩ t o) := by
  have h1 : Primitive T o ([v,A]++(m++([v,q]++rest))) ⟨s,h⟩ t := by
    simpa [List.append_assoc] using old
  rcases h1.split with ⟨w1,o1,orem,sum1,hentry,hrem⟩
  rcases hrem.split with ⟨w2,om,oexit,sum2,hm,hex⟩
  rcases hex.split with ⟨w3,o2,ol,sum3,hexit,hrest⟩
  rcases two_step_normalized hentry hs hneS free with
    ⟨i,j,a,eq1,hA,hpre,hmove,hafter,hs0,hv0,hA0⟩
  have hB : w2.robot=B := by
    have hlast := trace_last hm
    rw [hA,lastB] at hlast
    exact (Option.some.inj hlast).symm
  have hq : w3.robot=q := trace_last_concat (l:=[v]) (z:=q) hexit
  have hw1free := P2775BridgeTrace.end_free hentry free
  have hw2free := P2775BridgeTrace.end_free hm hw1free
  have hw1valid := (primitive_valid_final hentry hs valid)
  have hw2valid := (primitive_valid_final hm hw1valid.1 hw1valid.2)
  have hexit' : Primitive T o2 [v,q] ⟨B,w2.holes⟩ w3 := by
    have eq : w2=⟨B,w2.holes⟩ := by cases w2; simp_all
    rwa [←eq]
  have hBvalid : T.valid B := hB ▸ hw2valid.1
  have hBfree : w2.holes B=true := hB ▸ hw2free
  rcases two_step_normalized hexit' hBvalid hneQ hBfree with
    ⟨k,l,b,eq2,_,hbefore,hexitMove,hpost,hB0,hv1,hq1⟩
  have eqB : (⟨B,w2.holes⟩ : World)=w2 := by cases w2; simp_all
  rw [eqB] at hbefore
  have middle : Primitive T (j+om+k) m ⟨A,a⟩ ⟨B,b⟩ := by
    simpa using (hafter.append hm).append hbefore
  rcases split_at_free middle hA0 hz with ⟨mid,c,d,p,r,eq3,eqm,hp,hr,hwitness⟩
  have hfirst : Primitive T c ([v,A]++p) ⟨s,a⟩ mid := by
    simpa using hmove.append hp
  have hsecond : Primitive T d (r++[v,q]) mid ⟨q,b⟩ := by
    simpa using hr.append hexitMove
  have hsuffix : Primitive T (l+ol) rest ⟨q,b⟩ t := by
    simpa using hpost.append hrest
  have ea := (primitive_valid_final hpre hs valid).2
  have eb := (primitive_valid_final hbefore hw2valid.1 hw2valid.2).2
  exact ⟨⟨a,b,mid,i,c,d,l+ol,p,r,by omega,eqm,hpre,hfirst,hsecond,hsuffix,
    ⟨hs0,hv0,hA0⟩,⟨hB0,hv1,hq1⟩,hwitness,ea,eb⟩⟩

#print axioms extract_window
end P2775Concrete
