import CountLower
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

namespace Divide
variable (d : Divide T y s h P Q)
theorem rear_mem (b : Blocks T y s h P R U K I F) {e : Wire}
    (m : e∈laid R U K I F) (lo : level T y e.1.2≤h) (hi : level T y e.2≤h) :
    e∈R := by
  simp only [laid,List.mem_append] at m
  rcases m with (a|a|a)|a|a
  · exact a
  · exact False.elim (Nat.not_lt_of_ge hi (b.openOut _ a).2.1)
  · exact False.elim (Nat.not_lt_of_ge hi (b.waitOut _ a).2.1)
  · exact False.elim (Nat.not_lt_of_ge lo (b.backIn _ a).1)
  · exact False.elim (Nat.not_lt_of_ge lo (b.later _ a).1)

include d in
theorem center_block (b : Blocks T y s h P R U K I F)
    (g : Routing T y (joinStops h P Q) A (laid R U K I F))
    (c : Centered T y h (joinStops h P Q) (laid R U K I F)) : Centered T y h P R := by
  intro i lo hi
  have ci : level T y (ascent T y i)≤h := by
    have e : level T y (ascent T y i)=i := spine_project (ascent_spine d.vy) (Nat.le_trans hi d.bound)
    omega
  rcases c i lo hi with own|⟨two,q,z,rel,mz,stop⟩
  · exact .inl (rear_mem b own ci ci)
  have low : level T y q≤h := by
    have can := g.send _ rel
    simp only [CanSend,if_true] at can
    obtain ⟨_,t,_,l,r⟩ := can
    omega
  have rear : (1,z)∈P := by
    rcases List.mem_append.mp stop with m|m
    · exact m
    obtain ⟨e,me,eq⟩ := List.mem_map.mp m
    have one : h+e.1=1 := congrArg Prod.fst eq
    omega
  have rz : level T y z=1 := parking_projection (ascent_spine d.vy) (d.rear.1 _ rear).2
  exact .inr ⟨two,q,z,rear_mem b rel low ci,rear_mem b mz ci
    (show level T y z≤h by omega),rear⟩
end Divide

def CenterCost (T : RootedTree) (y s h : Nat) (P : List ParkEntry) (A : Holes)
    (a l c p : Nat) :=
  ∃ R i,
    let u := pickStock T y s h P A R true a
    let t := pickStock T y s h P A R false l
    Centered T y h P R ∧ RearPlan T y h P A R u t i ∧ u.length=a ∧ t.length=l ∧ i.length=c ∧
      rearPrice T s R u t i=p

theorem CenterCost.real {l c n} (g : CenterCost T y s h P A a l c n) :
    RearCost T y s h P A a l c n := by
  obtain ⟨R,i,_,rest⟩ := g
  exact PrefixCost.real ⟨R,i,rest⟩

theorem RearPlan.copy {u t : List Supply} {c : List Nat}
    (g : RearPlan T y h P J R u t c) (ax : Axis T y s h)
    (same : ∀ z, back T s (T.par s) z=true → H z=J z) : RearPlan T y h P H R u t c := by
  have stock : ∀ b, RearStock T y h P J b → RearStock T y h P H b := by
    intro b bg
    unfold RearStock at *
    rw [same _ (ax.is_back bg.1)]
    exact bg
  refine ⟨g.distinct,g.tasks,?_,fun b m => ⟨stock b (g.ready _ m).1,(g.ready _ m).2⟩,
    fun b m => ⟨stock b (g.locked _ m).1,(g.locked _ m).2⟩⟩
  intro e he
  obtain ⟨lo,can⟩ := g.pair _ he
  exact ⟨lo,by rw [CanSend,same _ (ax.is_back lo)]; exact can⟩

theorem Divide.counted (d : Divide T y s h P Q) (span : h=0 ∨ RearSpan T y s h J)
    (eq : SameFront T s J D) (vh : ValidHoles T.cutTree H)
    (same : ∀ z, back T s (T.par s) z=true → H z=J z)
    (route : Routing T y (joinStops h P Q) J L) :
    ∃ a l c p f, c≤2 ∧ CenterCost T y s h P H a l c p ∧ FrontCost T s Q D a l c f ∧
      p+(a+l+c)+f≤travel T L := by
  obtain ⟨M,g,le,center⟩ : ∃ M, Routing T y (joinStops h P Q) J M ∧ travel T M≤travel T L ∧
      Centered T y h (joinStops h P Q) M := by
    rcases span with hz|sp
    · exact ⟨L,route,Nat.le_refl _,by unfold Centered; intros; omega⟩
    · exact sp.centered (d.join d.rear d.low d.front) route
  obtain ⟨R,U,K,I,F,perm,b⟩ := blocks_exist T y s h P M
  have g' := g.perm perm
  have c' : Centered T y h (joinStops h P Q) (laid R U K I F) := by
    intro i lo hi
    rcases center i lo hi with own|⟨two,q,z,m,mz,p⟩
    · exact .inl (perm.mem_iff.mp own)
    exact .inr ⟨two,q,z,perm.mem_iff.mp m,perm.mem_iff.mp mz,p⟩
  obtain ⟨r,f⟩ := d.separate b eq g'
  rw [travel_perm T perm,d.price b] at le
  obtain ⟨best,lu,lk,bill⟩ := (r.copy d.toAxis same).sorted d.toAxis d.rear vh
  simp only [List.length_map] at best lu lk bill
  exact ⟨U.length,K.length,I.length,_,_,d.cap span g' c' b,
    ⟨R,_,d.center_block b g' c',best,lu,lk,List.length_map _,rfl⟩,
    ⟨_,_,_,_,f,List.length_map _,List.length_map _,List.length_map _,rfl⟩,by omega⟩

#print axioms Divide.center_block
#print axioms CenterCost.real
#print axioms RearPlan.copy
#print axioms Divide.counted

end P2775Temporal
