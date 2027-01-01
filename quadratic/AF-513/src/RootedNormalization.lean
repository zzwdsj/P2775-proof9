import RootedEncoding
namespace P2775Concrete
open P2775Tree P2775Staged P2775Trace P2775Global P2775Grammar

def RootedTree.color (T : RootedTree) (x : Nat) : Nat :=
  if T.vertices.contains x then 0 else 1

theorem RootedTree.color_valid (T : RootedTree) (x : Nat) :
    RootedTree.color T x=0 ↔ T.cutTree.valid x := by
  change ((if T.vertices.contains x then 0 else 1):Nat)=0 ↔ x∈T.vertices
  by_cases h : x∈T.vertices <;> simp [h]

theorem primitive_valid_final {T : CutTree} {o l s t}
    (h : Primitive T o l s t) (hv : T.valid s.robot) (hh : ValidHoles T s.holes) :
    T.valid t.robot ∧ ValidHoles T t.holes := by
  induction h with
  | nil w => exact ⟨hv,hh⟩
  | exchange hne h1 h2 hu hf he tail ih =>
    exact ih hv (valid_after_shift hh he.2.1)
  | robot edge h1 h2 tail ih => exact ih edge.2.1 hh

theorem primitive_no_initial_triple (T : RootedTree) {o l a b h t}
    (old : Primitive T.cutTree o ([b,a,b]++l) ⟨a,h⟩ t)
    (ha : T.valid a) (holes : ValidHoles T.cutTree h)
    (option : Optimal T.cutTree.distance (fun _ x y=>T.cutTree.edge x y) T.cutTree.edge ⟨a,h⟩ t.robot o ([b,a,b]++l)) : False := by
  have hedge := (trace_first (show Primitive T.cutTree o (b::(a::b::l)) ⟨a,h⟩ t from old)).1
  have cut := cut_from_metric T.cutTree.compatible hedge.2.2
  have hm := primitive_as_guarded (RootedTree.color T) (RootedTree.color_valid T) (o+([b,a,b]++l).length) old ha
  have opt := optimal_primitive_is_guarded (rooted_connected T) (RootedTree.color T) (RootedTree.color_valid T) holes option
  exact P2775BridgeTrace.no_initial_triple cut hedge hm opt

-- Two remaining trajectory-extraction obligations, now expressed
-- in the concrete elementary-move model of an ordinary finite
-- parent tree, rather than a generic abstract graph or metric.
def Opt (T : RootedTree) (s : World) (o : Nat) (l : List Nat) : Prop :=
  Optimal T.cutTree.distance (fun _ x y=>T.cutTree.edge x y) T.cutTree.edge s T.root o l

def ExcludeOtherPrimitive (T : RootedTree) : Prop :=
  ∀ (w t : World) (o v x : Nat) (e k l probe : List Nat),
    T.valid w.robot → ValidHoles T.cutTree w.holes → w.holes w.robot=true →
    t.robot=T.root → Child T.par T.root v x → x≠w.robot →
    (probe=[] ∨ probe=[T.par v,v]) →
    Excursion T.par T.root v x e → Park T.par T.root v x k →
    Continue T.par T.root v (T.par v) l →
    (e≠[x,v] ∨ k≠[] ∨ probe≠[]) →
    Primitive T.cutTree o ([v]++probe++e++k++[T.par v]++l) w t →
    Opt T w o ([v]++probe++e++k++[T.par v]++l) → False

def ExcludeSamePrimitive (T : RootedTree) : Prop :=
  ∀ (w t : World) (o v : Nat) (e k l : List Nat),
    T.valid w.robot → ValidHoles T.cutTree w.holes → w.holes w.robot=true →
    t.robot=T.root → Excursion T.par T.root v w.robot e →
    Park T.par T.root v w.robot k → Continue T.par T.root v (T.par v) l →
    Primitive T.cutTree o ([v,T.par v,v]++e++k++[T.par v]++l) w t →
    Opt T w o ([v,T.par v,v]++e++k++[T.par v]++l) → False

theorem primitive_normalize_two_obligations (T : RootedTree)
    (other : ExcludeOtherPrimitive T) (same : ExcludeSamePrimitive T)
    {o l w t} (old : Primitive T.cutTree o l w t)
    (hr : T.valid w.robot) (hv : ValidHoles T.cutTree w.holes) (free : w.holes w.robot=true)
    (goal : t.robot=T.root) (opt : Opt T w o l) :
    Canonical T.par T.root w.robot l := by
  induction l generalizing o w t with
  | nil =>
    have h := (trace_walk old).end_mem
    have eq : t.robot=w.robot := by simpa using h
    rw [←eq,goal]
    exact .straight .stop
  | cons v l ih =>
    have hs : w.robot≠T.root := by
      intro ht
      have hh := opt w 0 [] ht (.nil _)
      simp at hh
    rcases trace_first old with ⟨edge,q,i,j,hsum,hq,hpre,hpost⟩
    have opt' : Optimal T.cutTree.distance (fun _ x y=>T.cutTree.edge x y) T.cutTree.edge w t.robot (i+j) ([v]++l) := by
      simpa [hsum,goal,Opt] using opt
    have suf := optimal_suffix hpre hpost opt'
    have suf' : Opt T q j l := by simpa [goal,Opt] using suf
    rcases primitive_valid_final hpre hr hv with ⟨hqvalid,hqholes⟩
    have hqfree := P2775BridgeTrace.end_free hpre free
    have can := ih hpost hqvalid hqholes hqfree goal suf'
    rw [hq] at can
    have actual := cut_edge_to_rooted T edge
    have decide : Canonical T.par T.root w.robot (v::l) ∨ BadExtension T.par T.root w.robot v (v::l) := by
      rcases actual.2.2 with h|h
      · exact extend_up T.par T.root h can
      · exact extend_down T.par T.root hs h can
    rcases decide with yes|bad
    · exact yes
    · exfalso
      generalize he : v::l=trace at old opt bad
      cases bad with
      | triple rest =>
        cases w with
        | mk a h => exact primitive_no_initial_triple T old hr hv (by simpa [Opt,goal] using opt)
      | otherChild x e k l probe hx hne hp hex hk hc hn =>
        exact other w t o v x e k l probe hr hv free goal hx hne hp hex hk hc hn old opt
      | sameChildProbe e k l hx hk hc =>
        exact same w t o v e k l hr hv free goal hx hk hc old opt

#print axioms primitive_no_initial_triple
#print axioms primitive_normalize_two_obligations
end P2775Concrete
