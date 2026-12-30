import FirstFork
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual
variable {T : RootedTree}

theorem suffix_exact {u r o F t}
    (vu : T.valid u) (ne : u ≠ T.root)
    (vf : ValidHoles T.cutTree F) (fu : F u=true) (fp : F (T.par u)=true)
    (cont : Continue T.par T.root u (T.par u) r)
    (run : Primitive T.cutTree o r ⟨T.par u,F⟩ t) (goal : t.robot=T.root) :
    ∃ P, ValidParks T.cutTree (ascent T u) (T.dep u) 0 P ∧
      ExactRoute T.cutTree (ascent T u) (T.dep u) P F o ∧
      (routeWords (ascent T u) (T.dep u) P).flatten=T.par u::r ∧
      T.dep u + 2*P.length = r.length+1 := by
  have edge : T.cutTree.edge u (T.par u) :=
    rooted_edge_to_cut T ⟨vu,T.parent_mem _ vu ne,.inl ⟨ne,rfl⟩⟩
  have full : Primitive T.cutTree o (T.par u::r) ⟨u,F⟩ t := .robot edge fu fp run
  obtain ⟨P,vp,eq⟩ := straight_route full vu ne (.step _ _ ne cont)
  change ValidParks T.cutTree (ascent T u) (T.dep u) 0 P at vp
  change (routeWords (ascent T u) (T.dep u) P).flatten=_ at eq
  have dep := T.depth_step _ vu ne
  refine ⟨P,vp,?_,eq,?_⟩
  · apply (rooted_route_iff (ascent_spine vu) (by omega) vp vf fu o).mp
    refine ⟨t.holes,o,?_,Nat.le_refl _⟩
    rw [eq,ascent_root vu,← goal]
    exact full
  · have h := up_length (Nat.zero_le _) vp
    change (routeWords _ _ _).flatten.length = _ at h
    simpa [eq] using h.symm


theorem split_crossing {q u a c m r o h t}
    (old : Primitive T.cutTree o ([u,a]++m++[u,q]++r) ⟨q,h⟩ t)
    (vq : T.valid q) (valid : ValidHoles T.cutTree h) (free : h q=true)
    (na : q≠a) (nc : c≠q) (last : (a::m).getLast?=some c) :
    ∃ E F i j k, i+j+k=o ∧ Primitive T.cutTree i [] ⟨q,h⟩ ⟨q,E⟩ ∧
      Primitive T.cutTree j ([a]++m++[u]) ⟨u,E⟩ ⟨u,F⟩ ∧
      Primitive T.cutTree k r ⟨q,F⟩ t ∧
      E q=true ∧ E u=true ∧ E a=true ∧ F c=true ∧ F u=true ∧ F q=true := by
  simp only [List.append_assoc] at old
  obtain ⟨w,i,j,h1,left,tail⟩ := Trace.split old
  obtain ⟨z,b,d,h2,mid,right⟩ := Trace.split tail
  obtain ⟨v,f,g,h3,out,rest⟩ := Trace.split right
  obtain ⟨i₁,i₂,E,ei,wa,pre,mv,after,eq,eu,ea⟩ := two_step_normalized left vq na free
  have zc : z.robot=c := by
    have hh := trace_last mid
    rw [wa,last] at hh
    exact (Option.some.inj hh).symm
  have vw := primitive_valid_final left vq valid
  have vz := primitive_valid_final mid vw.1 vw.2
  have fz := end_free mid (end_free left free)
  cases z with
  | mk x H =>
    change x=c at zc
    subst x
    obtain ⟨f₁,f₂,F,ef,_,before,mv',post,fc,fu,fq⟩ := two_step_normalized out vz.1 nc fz
    have ua : T.cutTree.edge u a := by
      cases trace_walk mv with
      | cons _ tail => cases tail with | cons e _ => exact e
    have cu := (trace_first mv').1
    have inner : Primitive T.cutTree (i₂+b+f₁) m ⟨a,E⟩ ⟨c,F⟩ := by
      simpa using (after.append mid).append before
    have finish : Primitive T.cutTree 0 [u] ⟨c,F⟩ ⟨u,F⟩ := .robot cu fc fu (.nil _)
    refine ⟨E,F,i₁,i₂+b+f₁,f₂+g,by omega,pre,?_,by simpa using post.append rest,
      eq,eu,ea,fc,fu,fq⟩
    exact .robot ua eu ea (by simpa using inner.append finish)



structure Crossing (T : RootedTree) (w : World) (o : Nat) (l : List Nat) where
  p : List Nat
  u : Nat
  a : Nat
  c : Nat
  m : List Nat
  r : List Nat
  E : Holes
  F : Holes
  i : Nat
  j : Nat
  k : Nat
  P : List ParkEntry
  approach : Approach T w.robot p u
  fork : ForkAt T u a
  vu : T.valid u
  ca : Child T.par T.root u a
  cc : Child T.par T.root u c
  continuation : Continue T.par T.root u (T.par u) r
  shape : l=p++[u]++m++[T.par u]++r
  long : 4 ≤ m.length
  pre : Primitive T.cutTree i p w ⟨T.par u,E⟩
  inner : Primitive T.cutTree j m ⟨u,E⟩ ⟨u,F⟩
  entrance : E (T.par u)=true ∧ E u=true ∧ E a=true
  exit : F c=true ∧ F u=true ∧ F (T.par u)=true
  parks : ValidParks T.cutTree (ascent T u) (T.dep u) 0 P
  assignment : ExactRoute T.cutTree (ascent T u) (T.dep u) P F k
  words : (routeWords (ascent T u) (T.dep u) P).flatten=T.par u::r
  obs : i+j+k=o
  total : i+p.length+1+j+m.length+k+T.dep u+2*P.length=o+l.length

theorem extract_crossing {w t : World} {o p u a e k r}
    (hr : T.valid w.robot) (valid : ValidHoles T.cutTree w.holes)
    (free : w.holes w.robot=true) (goal : t.robot=T.root)
    (app : Approach T w.robot p u) (fork : ForkAt T u a)
    (exc : Excursion T.par T.root u a e) (deep : e≠[a,u])
    (pk : Park T.par T.root u a k) (co : Continue T.par T.root u (T.par u) r)
    (run : Primitive T.cutTree o (p++[u]++e++k++[T.par u]++r) w t) :
    Nonempty (Crossing T w o (p++[u]++e++k++[T.par u]++r)) := by
  obtain ⟨m,c,eq,last,cc,len⟩ := window_shape exc pk
  obtain ⟨endp,ne⟩ := approach_end app
  have ca := excursion_first _ _ exc
  have shape : p++[u]++e++k++[T.par u]++r =
      p++([u,a]++m++[u,T.par u]++r) := by
    rw [List.append_assoc (p++[u]) e k,eq]
    simp [List.append_assoc]
  rw [shape] at run
  obtain ⟨z,b,d,sum,left,right⟩ := Trace.split run
  have vz := primitive_valid_final left hr valid
  have fz := end_free left free
  have zq := Option.some.inj ((trace_last left).symm.trans endp)
  have vv := trace_valid_mem right vz.1
  have vu : T.valid u := vv u (by simp)
  have va : T.valid a := vv a (by simp)
  have vc : T.valid c := by
    have mem := List.mem_of_getLast? last
    exact vv c (by rcases List.mem_cons.mp mem with rfl|h <;> simp_all only [List.mem_append,List.mem_cons, true_or, or_true])
  have ez : z=⟨T.par u,z.holes⟩ := by rw [← zq]
  rw [ez] at right left
  obtain ⟨E,F,i,j,h,fee,pre,inner,rest,ep,eu,ea,fc,fu,fp⟩ :=
    split_crossing (T:=T) right (T.parent_mem _ vu ne) vz.2 (by rwa [← zq])
      (child_not_parent T vu va ne ca).symm (child_not_parent T vu vc ne cc) last
  have before : Primitive T.cutTree (b+i) p w ⟨T.par u,E⟩ := by simpa using left.append pre
  have ve := (primitive_valid_final before hr valid).2
  have vf := (primitive_valid_final inner vu ve).2
  obtain ⟨P,vp,route,words,steps⟩ := suffix_exact vu ne vf fu fp co rest goal
  refine ⟨⟨p,u,a,c,e++k,r,E,F,b+i,j,h,P,app,fork,vu,ca,cc,co,
    by simp [List.append_assoc],len.resolve_left deep,before,by rwa [eq],
    ⟨ep,eu,ea⟩,⟨fc,fu,fp⟩,vp,route,words,by omega,?_⟩⟩
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega



#print axioms suffix_exact
#print axioms split_crossing
#print axioms extract_crossing
end P2775Temporal

