import TeachingOffer
namespace TeachingInitialFront
open P2775Temporal P2775Tree P2775Staged P2775Concrete P2775Matching
open P2775Temporal.AFBridge
open TeachingOffer

theorem cover_perm {p:Nat→Prop} {xs ys:List Nat} (h:Covers p xs) (pm:xs.Perm ys):Covers p ys:=
  ⟨pm.nodup_iff.mp h.1,fun x=>pm.mem_iff.symm.trans (h.2 x)⟩

theorem lender_send {T:RootedTree} {s:Nat} {B:Holes} {Q:List ParkEntry} {a:Supply} {v:Nat}
    (h:Lender T s B a):FromFront T s Q B a v:=by
  obtain ⟨hf,hb,hl⟩:=h
  refine ⟨hl,?_⟩
  unfold CanSend
  simp [hf,hb,hl]

theorem move_front_lock {T:RootedTree} {s:Nat} {Q:List ParkEntry} {B:Holes}
    {F:List Wire} {u k:List Nat} {i:List Supply} {v:Nat}
    (h:FrontPlan T s Q B F u (v::k) i):
    FrontPlan T s Q B F (v::u) k i ∧ frontPrice T s F (v::u) k i=frontPrice T s F u (v::k) i:=by
  have pm:(u++v::k).Perm (v::(u++k)):=List.perm_middle
  refine ⟨⟨h.distinct,cover_perm h.tasks (pm.append_right _),h.pair,h.borrow,?_⟩,?_⟩
  · intro w m
    exact h.waitFor w (by simp [m])
  · simp [frontPrice,weight];omega

theorem drop_lender {T:RootedTree} {s:Nat} {Q:List ParkEntry} {B:Holes}
    {F:List Wire} {u k:List Nat} {i:List Supply} {a:Supply}
    (h:FrontPlan T s Q B F u k (a::i)):
    FrontPlan T s Q B F u k i ∧ frontPrice T s F u k i≤frontPrice T s F u k (a::i):=by
  refine ⟨⟨(List.nodup_cons.mp h.distinct).2,h.tasks,h.pair,?_,h.waitFor⟩,?_⟩
  · intro x m
    exact h.borrow x (by simp [m])
  · simp [frontPrice,depthSum,weight]

theorem consume_open_lender {T:RootedTree} {s:Nat} {Q:List ParkEntry} {B:Holes}
    {F:List Wire} {u k:List Nat} {i:List Supply} {a:Supply} {v:Nat}
    (h:FrontPlan T s Q B F (v::u) k (a::i)):
    FrontPlan T s Q B ((a,v)::F) u k i∧
      frontPrice T s ((a,v)::F) u k i≤frontPrice T s F (v::u) k (a::i):=by
  have pm1:(i++a::F.map Prod.fst).Perm (a::(i++F.map Prod.fst)):=List.perm_middle
  have pm2:((u++k)++v::F.map Prod.snd).Perm (v::((u++k)++F.map Prod.snd)):=List.perm_middle
  refine ⟨⟨pm1.nodup_iff.mpr h.distinct,cover_perm h.tasks pm2.symm,?_,?_,h.waitFor⟩,?_⟩
  · intro e m
    rcases List.mem_cons.mp m with rfl|m
    · exact lender_send (h.borrow a (by simp))
    · exact h.pair e m
  · intro x m
    exact h.borrow x (by simp [m])
  · have d:=dist_triangle T.cutTree.cuts a.2 (T.par s) v
    rw [dist_symm _ a.2 (T.par s)] at d
    simp only [frontPrice,travel,List.map_cons,List.sum_cons,spanFee,depthSum,weight,List.map_cons] at *
    change dist T.cutTree.cuts a.2 v≤dist T.cutTree.cuts (T.par s) a.2+dist T.cutTree.cuts (T.par s) v at d
    unfold CutTree.distance at *
    omega

theorem consume_locked_lender {T:RootedTree} {s:Nat} {Q:List ParkEntry} {B:Holes}
    {F:List Wire} {u k:List Nat} {i:List Supply} {a:Supply} {v:Nat}
    (h:FrontPlan T s Q B F u (v::k) (a::i)):
    FrontPlan T s Q B ((a,v)::F) u k i∧
      frontPrice T s ((a,v)::F) u k i≤frontPrice T s F u (v::k) (a::i):=by
  obtain ⟨g,eq⟩:=move_front_lock h
  have ⟨r,b⟩:=consume_open_lender g
  exact ⟨r,by omega⟩

theorem move_locked_cost {T:RootedTree} {s a l b p:Nat} {Q:List ParkEntry} {B:Holes}
    (h:FrontCost T s Q B a (l+1) b p):FrontCost T s Q B (a+1) l b p:=by
  obtain ⟨F,u,k,i,g,au,kl,bi,c⟩:=h
  cases k with
  | nil => simp at kl
  | cons v k =>
    obtain ⟨r,e⟩:=move_front_lock g
    exact ⟨F,v::u,k,i,r,by simp [au],by simp at kl;omega,bi,e.trans c⟩

theorem remove_lender_cost {T:RootedTree} {s a l b p:Nat} {Q:List ParkEntry} {B:Holes}
    (h:FrontCost T s Q B a l (b+1) p):∃ p'≤p,FrontCost T s Q B a l b p':=by
  obtain ⟨F,u,k,i,g,au,kl,bi,c⟩:=h
  cases i with
  | nil => simp at bi
  | cons v i =>
    obtain ⟨r,e⟩:=drop_lender g
    exact ⟨_,by omega,F,u,k,i,r,au,kl,by simp at bi;omega,rfl⟩

theorem pay_open_cost {T:RootedTree} {s a l b p:Nat} {Q:List ParkEntry} {B:Holes}
    (h:FrontCost T s Q B (a+1) l (b+1) p):∃ p'≤p,FrontCost T s Q B a l b p':=by
  obtain ⟨F,u,k,i,g,au,kl,bi,c⟩:=h
  cases i with
  | nil => simp at bi
  | cons v i =>
    cases u with
    | nil => simp at au
    | cons w u =>
      obtain ⟨r,e⟩:=consume_open_lender g
      exact ⟨_,by omega,_,u,k,i,r,by simp at au;omega,kl,by simp at bi;omega,rfl⟩

theorem pay_locked_cost {T:RootedTree} {s a l b p:Nat} {Q:List ParkEntry} {B:Holes}
    (h:FrontCost T s Q B a (l+1) (b+1) p):∃ p'≤p,FrontCost T s Q B a l b p':=by
  obtain ⟨F,u,k,i,g,au,kl,bi,c⟩:=h
  cases i with
  | nil => simp at bi
  | cons v i =>
    cases k with
    | nil => simp at kl
    | cons w k =>
      obtain ⟨r,e⟩:=consume_locked_lender g
      exact ⟨_,by omega,_,u,k,i,r,au,by simp at kl;omega,by simp at bi;omega,rfl⟩

#print axioms move_front_lock
#print axioms drop_lender
#print axioms consume_open_lender
#print axioms consume_locked_lender
#print axioms move_locked_cost
#print axioms remove_lender_cost
#print axioms pay_open_cost
#print axioms pay_locked_cost
end TeachingInitialFront
