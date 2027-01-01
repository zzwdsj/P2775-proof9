import AFChainKernel
set_option maxHeartbeats 1000000
namespace AFProject
def pref (xs : List Int) (p : Nat) : Int := (xs.take p).sum
theorem pref_zero (xs : List Int) : pref xs 0 = 0 := by simp [pref]
theorem pref_cons (x : Int) (xs : List Int) (p : Nat) : pref (x::xs) (p+1)=x+pref xs p := by
  simp [pref,List.take_succ_cons,List.sum_cons]
theorem pref_next_ge (xs : List Int) (z : Int) (q : Nat) (hq:q<xs.length)
    (hz:∀ v ∈ xs,z≤v) : pref xs q + z ≤ pref xs (q+1) := by
  have he := List.getElem?_eq_getElem (l:=xs) (i:=q) hq
  have h := hz xs[q] (List.getElem_mem hq)
  simp only [pref,List.take_succ,he,Option.toList_some,AFKernels.sum_append_int,List.sum_cons,List.sum_nil,Int.add_zero]
  omega
structure Result where
  g : Nat
  w : Nat
  cost : Int
deriving DecidableEq, Repr
def addOld (x : Int) (r : Result) : Result := ⟨r.g+1,r.w,r.cost+x⟩
def addNew (x : Int) (r : Result) : Result := ⟨r.g,r.w+1,r.cost+x⟩
def mergeTake : Nat → List Int → List Int → Result
  | 0,_,_ => ⟨0,0,0⟩
  | n+1,[],[] => ⟨0,0,0⟩
  | n+1,x::xs,[] => addOld x (mergeTake n xs [])
  | n+1,[],y::ys => addNew y (mergeTake n [] ys)
  | n+1,x::xs,y::ys => if x≤y then addOld x (mergeTake n xs (y::ys))
                     else addNew y (mergeTake n (x::xs) ys)
def Optimal (G W : List Int) (s : Nat) (r : Result) : Prop :=
    r.g+r.w=s ∧ r.g≤G.length ∧ r.w≤W.length ∧
    r.cost=pref G r.g+pref W r.w ∧
    ∀ p q, p+q=s → p≤G.length → q≤W.length → r.cost≤pref G p+pref W q
theorem addOld_opt (x : Int) (G W : List Int) (s : Nat) (r : Result)
    (ho : Optimal G W s r) (hx:∀ z∈W,x≤z) :
    Optimal (x::G) W (s+1) (addOld x r) := by
  obtain ⟨hr,hg,hw,hc,hmin⟩ := ho
  refine ⟨by simp [addOld]; omega, by simp [addOld]; omega, by simp [addOld,hw],?_,?_⟩
  · simp [addOld,pref_cons,hc,Int.add_assoc,Int.add_comm,Int.add_left_comm]
  · intro p q hp hpc hqc
    cases p with
    | zero =>
      have hq : q=s+1 := by omega
      have h := hmin 0 s (by omega) (by omega) (by omega)
      have h' := pref_next_ge W x s (by omega) hx
      simp [addOld,pref_zero,hq] at *
      omega
    | succ p =>
      have h := hmin p q (by omega) (by simp at hpc; omega) hqc
      simp only [addOld,pref_cons]
      omega
theorem addNew_opt (y : Int) (G W : List Int) (s : Nat) (r : Result)
    (ho : Optimal G W s r) (hy:∀ z∈G,y≤z) :
    Optimal G (y::W) (s+1) (addNew y r) := by
  obtain ⟨hr,hg,hw,hc,hmin⟩ := ho
  refine ⟨by simp [addNew]; omega, by simp [addNew,hg], by simp [addNew]; omega,?_,?_⟩
  · simp [addNew,pref_cons,hc,Int.add_assoc,Int.add_comm,Int.add_left_comm]
  · intro p q hp hpc hqc
    cases q with
    | zero =>
      have hp : p=s+1 := by omega
      have h := hmin s 0 (by omega) (by omega) (by omega)
      have h' := pref_next_ge G y s (by omega) hy
      simp [addNew,pref_zero,hp] at *
      omega
    | succ q =>
      have h := hmin p q (by omega) hpc (by simp at hqc; omega)
      simp only [addNew,pref_cons]
      omega
theorem mergeTake_optimal (G W : List Int) (s : Nat)
    (hG:G.Pairwise (·≤·)) (hW:W.Pairwise (·≤·)) (hs:s≤G.length+W.length) :
    Optimal G W s (mergeTake s G W) := by
  induction s generalizing G W with
  | zero =>
    refine ⟨rfl,by simp [mergeTake],by simp [mergeTake],by simp [mergeTake,pref_zero],?_⟩
    intro p q hp _ _
    have hp' : p=0 ∧ q=0 := by omega
    simp [mergeTake,hp'.1,hp'.2,pref_zero]
  | succ s ih =>
    cases G with
    | nil =>
      cases W with
      | nil => simp at hs
      | cons w W =>
        have hp := List.pairwise_cons.mp hW
        have h := ih [] W hG hp.2 (by simp at hs ⊢; omega)
        exact addNew_opt w [] W s _ h (by simp)
    | cons g G =>
      have hp := List.pairwise_cons.mp hG
      cases W with
      | nil =>
        have h := ih G [] hp.2 hW (by simp at hs ⊢; omega)
        exact addOld_opt g G [] s _ h (by simp)
      | cons w W =>
        have hq := List.pairwise_cons.mp hW
        by_cases h : g≤w
        · have h' := ih G (w::W) hp.2 hW (by simp at hs ⊢; omega)
          simp only [mergeTake,h,if_true]
          apply addOld_opt _ _ _ _ _ h'
          intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with he|he
          · omega
          · exact Int.le_trans h (hq.1 z he)
        · have h' := ih (g::G) W hG hq.2 (by simp at hs ⊢; omega)
          simp only [mergeTake,h,if_false]
          apply addNew_opt _ _ _ _ _ h'
          intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with he|he
          · omega
          · exact Int.le_trans (by omega) (hp.1 z he)
def price (R : Int) (xs : List Int) (p : Int) : Int :=
    if p<0 then -R*p else if (xs.length:Int)≤p then pref xs xs.length+R*(p-xs.length) else pref xs p.toNat
def rank (R : Int) (xs : List Int) (p : Int) : Int :=
    if p<0 then -R else if (xs.length:Int)≤p then R else xs[p.toNat]?.getD 0
theorem price_lo (R : Int) (xs : List Int) (p : Int) (hp:p≤0) :
    price R xs p = -R*p := by
  by_cases h:p<0
  · simp [price,h]
  · have p0 : p=0 := by omega
    by_cases hz : xs.length=0
    · simp [price,p0,hz,pref_zero]
    · simp [price,p0,show ¬ (xs.length:Int)≤0 by omega,pref_zero]
theorem price_hi (R : Int) (xs : List Int) (p : Int) (hp:(xs.length:Int)≤p) :
    price R xs p = pref xs xs.length + R*(p-xs.length) := by
  have h : ¬ p<0 := by omega
  simp [price,h,hp]
theorem price_inside (R : Int) (xs : List Int) (p : Int) (hp:0≤p) (hl:p≤xs.length) :
    price R xs p = pref xs p.toNat := by
  by_cases h : (xs.length:Int)≤p
  · have he : p=(xs.length:Int) := by omega
    rw [he]
    simp [price,show ¬ (xs.length:Int)<0 by omega]
  · simp [price,show ¬p<0 by omega,h]
theorem pref_next (xs : List Int) (q : Nat) (hq:q<xs.length) :
    pref xs (q+1)-pref xs q = xs[q] := by
  simp only [pref,List.take_succ,List.getElem?_eq_getElem hq,Option.toList_some,AFKernels.sum_append_int,List.sum_cons,List.sum_nil,Int.add_zero]
  omega
theorem price_slope (R : Int) (xs : List Int) (p : Int) :
    price R xs (p+1)-price R xs p=rank R xs p := by
  by_cases hn : p<0
  · rw [price_lo R xs p (by omega),price_lo R xs (p+1) (by omega)]
    simp [rank,hn,Int.mul_add]
    omega
  · by_cases hh:(xs.length:Int)≤p
    · rw [price_hi R xs p hh,price_hi R xs (p+1) (by omega)]
      simp [rank,hn,hh,Int.mul_sub,Int.mul_add]
      omega
    · rw [price_inside R xs p (by omega) (by omega),price_inside R xs (p+1) (by omega) (by omega)]
      have hnat : (p+1).toNat=p.toNat+1 := by omega
      have h : p.toNat<xs.length := by omega
      rw [hnat,pref_next xs _ h]
      simp [rank,hn,hh,List.getElem?_eq_getElem h]
theorem rank_bounds (R : Int) (xs : List Int) (hR:0≤R)
    (hx:∀ v∈xs,-R≤v∧v≤R) (p : Int) : -R≤rank R xs p ∧ rank R xs p≤R := by
  by_cases hn:p<0
  · simp [rank,hn]; omega
  · by_cases hh:(xs.length:Int)≤p
    · simp [rank,hn,hh]; omega
    · have hf : p.toNat<xs.length := by omega
      simpa [rank,hn,hh,List.getElem?_eq_getElem hf] using hx xs[p.toNat] (List.getElem_mem hf)
theorem rank_mono (R : Int) (xs : List Int) (hR:0≤R)
    (hx:∀ v∈xs,-R≤v∧v≤R) (hs:xs.Pairwise (·≤·)) (p q : Int) (hpq:p≤q) :
    rank R xs p≤rank R xs q := by
  by_cases hn:p<0
  · simp [rank,hn]
    exact (rank_bounds R xs hR hx q).1
  · by_cases hh:(xs.length:Int)≤q
    · simp [rank,show ¬q<0 by omega,hh]
      exact (rank_bounds R xs hR hx p).2
    · have hp:p.toNat<xs.length := by omega
      have hq:q.toNat<xs.length := by omega
      simp [rank,hn,show ¬q<0 by omega,hh,show ¬(xs.length:Int)≤p by omega,List.getElem?_eq_getElem hp,List.getElem?_eq_getElem hq]
      by_cases he:p.toNat=q.toNat
      · simp [he]
      · exact List.pairwise_iff_getElem.mp hs _ _ hp hq (by omega)
theorem price_convex (R : Int) (xs : List Int) (hR:0≤R)
    (hx:∀ v∈xs,-R≤v∧v≤R) (hs:xs.Pairwise (·≤·)) :
    AFKernels.Convex (price R xs) := by
  intro p q hpq
  rw [price_slope,price_slope]
  exact rank_mono R xs hR hx hs p q hpq
def splitCost (R : Int) (G W : List Int) (s z : Int) : Int :=
    price R G (s-z)+price R W z
theorem split_slope (R : Int) (G W : List Int) (s z : Int) :
    splitCost R G W s (z+1)-splitCost R G W s z =
      rank R W z-rank R G (s-z-1) := by
  have h1 := price_slope R G (s-z-1)
  have h2 := price_slope R W z
  have h3 : s-z-1+1=s-z := by omega
  have h4 : s-(z+1)=s-z-1 := by omega
  rw [h3] at h1
  unfold splitCost
  rw [h4]
  omega
theorem split_convex (R : Int) (G W : List Int) (hR:0≤R)
    (hG:∀ v∈G,-R≤v∧v≤R) (hW:∀ v∈W,-R≤v∧v≤R)
    (hsG:G.Pairwise (·≤·)) (hsW:W.Pairwise (·≤·)) (s:Int) :
    AFKernels.Convex (splitCost R G W s) := by
  intro p q hpq
  rw [split_slope,split_slope]
  have h1 := rank_mono R W hR hW hsW p q hpq
  have h2 := rank_mono R G hR hG hsG (s-q-1) (s-p-1) (by omega)
  omega
theorem noninc_nat (F : Int→Int) (x:Int) (d:Nat)
    (hn:∀ z,x≤z→z<x+(d:Int)→F (z+1)≤F z) : F (x+(d:Int))≤F x := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := ih (fun z h1 h2 => hn z h1 (by omega))
    have h' := hn (x+(d:Int)) (by omega) (by omega)
    simp only [Int.natCast_succ,←Int.add_assoc]
    exact Int.le_trans h' h
theorem noninc_range (F : Int→Int) (x y:Int) (hxy:x≤y)
    (hn:∀ z,x≤z→z<y→F (z+1)≤F z) : F y≤F x := by
  let d := (y-x).toNat
  have hd : x+(d:Int)=y := by dsimp [d]; omega
  have h := noninc_nat F x d (by rw [hd]; exact hn)
  rwa [hd] at h
theorem nondec_range (F : Int→Int) (x y:Int) (hxy:x≤y)
    (hn:∀ z,x≤z→z<y→F z≤F (z+1)) : F x≤F y := by
  have h := noninc_range (fun z => -F z) x y hxy (by intro z hx hy; have h := hn z hx hy; simp; omega)
  dsimp at h
  omega
theorem convex_left (F : Int→Int) (hc:AFKernels.Convex F) (r x y:Int)
    (hxy:x≤y) (hyr:y≤r) (hprev:F r≤F (r-1)) : F y≤F x := by
  apply noninc_range F x y hxy
  intro z hx hz
  have h := hc z (r-1) (by omega)
  have h1 : r-1+1=r := by omega
  rw [h1] at h
  omega
theorem convex_right (F : Int→Int) (hc:AFKernels.Convex F) (r x y:Int)
    (hxy:x≤y) (hrx:r≤x) (hnext:F r≤F (r+1)) : F x≤F y := by
  apply nondec_range F x y hxy
  intro z hx hz
  have h := hc r z (by omega)
  omega
theorem capped_min (F : Int→Int) (hc:AFKernels.Convex F) (r M v z:Int)
    (hr:0≤r∧r≤M) (hv:0≤v∧v≤M)
    (hz:0≤z∧z≤v)
    (hprev:0<r→F r≤F (r-1)) (hnext:r<M→F r≤F (r+1)) :
    F (min r v)≤F z := by
  by_cases h : r≤v
  · rw [Int.min_eq_left h]
    by_cases hh:z≤r
    · by_cases he:z=r
      · simp [he]
      · exact convex_left F hc r z r hh (by omega) (hprev (by omega))
    · exact convex_right F hc r r z (by omega) (by omega) (hnext (by omega))
  · rw [Int.min_eq_right (by omega)]
    exact convex_left F hc r z v hz.2 (by omega) (hprev (by omega))
theorem optimal_value (R : Int) (G W : List Int) (s:Nat) (r:Result) (h:Optimal G W s r) :
    splitCost R G W s r.w=r.cost := by
  obtain ⟨hn,hg,hw,hc,hmin⟩ := h
  have he : (s:Int)-(r.w:Int)=r.g := by omega
  unfold splitCost
  rw [he,price_inside R G r.g (by omega) (by omega),price_inside R W r.w (by omega) (by omega)]
  simpa using hc.symm
theorem optimal_neighbour_left (R : Int) (G W : List Int) (s:Nat) (r:Result) (h:Optimal G W s r)
    (hR:0≤R) (hW:∀ v∈W,-R≤v∧v≤R) (hr:0<r.w) :
    splitCost R G W s r.w≤splitCost R G W s ((r.w:Int)-1) := by
  obtain ⟨hn,hg,hw,hc,hmin⟩ := h
  by_cases h : r.g<G.length
  · have hm := hmin (r.g+1) (r.w-1) (by omega) (by omega) (by omega)
    rw [optimal_value R G W s r ⟨hn,hg,hw,hc,hmin⟩]
    have he : (s:Int)-((r.w:Int)-1)=r.g+1 := by omega
    unfold splitCost
    rw [he,price_inside R G _ (by omega) (by omega),price_inside R W _ (by omega) (by omega)]
    have h1 : ((r.g:Int)+1).toNat=r.g+1 := by omega
    have h2 : ((r.w:Int)-1).toNat=r.w-1 := by omega
    rwa [h1,h2]
  · have hs := split_slope R G W s ((r.w:Int)-1)
    have h1:(r.w:Int)-1+1=r.w := by omega
    have h2:(s:Int)-((r.w:Int)-1)-1=G.length := by omega
    rw [h1,h2] at hs
    have h' := (rank_bounds R W hR hW ((r.w:Int)-1)).2
    have hG : rank R G G.length=R := by simp [rank,show ¬(G.length:Int)<0 by omega]
    rw [hG] at hs
    omega
theorem optimal_neighbour_right (R : Int) (G W : List Int) (s:Nat) (r:Result) (h:Optimal G W s r)
    (hR:0≤R) (hW:∀ v∈W,-R≤v∧v≤R) (hr:r.w<W.length) :
    splitCost R G W s r.w≤splitCost R G W s ((r.w:Int)+1) := by
  obtain ⟨hn,hg,hw,hc,hmin⟩ := h
  by_cases h : 0<r.g
  · have hm := hmin (r.g-1) (r.w+1) (by omega) (by omega) (by omega)
    rw [optimal_value R G W s r ⟨hn,hg,hw,hc,hmin⟩]
    have he : (s:Int)-((r.w:Int)+1)=r.g-1 := by omega
    unfold splitCost
    rw [he,price_inside R G _ (by omega) (by omega),price_inside R W _ (by omega) (by omega)]
    have h1 : ((r.g:Int)-1).toNat=r.g-1 := by omega
    have h2 : ((r.w:Int)+1).toNat=r.w+1 := by omega
    rwa [h1,h2]
  · have hs := split_slope R G W s r.w
    have h2:(s:Int)-(r.w:Int)-1=(-1:Int) := by omega
    rw [h2] at hs
    have h' := (rank_bounds R W hR hW r.w).1
    have hG : rank R G (-1) = -R := by simp [rank]
    rw [hG] at hs
    omega

def clampRank (G W : List Int) (s:Int) : Nat := min s.toNat (G.length+W.length)
def mergeClamped (G W : List Int) (s:Int) : Result := mergeTake (clampRank G W s) G W
def mergedPrice (R:Int) (G W : List Int) (s:Int) : Int :=
    (mergeClamped G W s).cost+R*((s-(clampRank G W s:Int)).natAbs:Int)
theorem mergedPrice_neighbours (R : Int) (G W : List Int) (hR:0≤R)
    (hG:∀ v∈G,-R≤v∧v≤R) (hW:∀ v∈W,-R≤v∧v≤R)
    (hsG:G.Pairwise (·≤·)) (hsW:W.Pairwise (·≤·)) (s:Int) :
    let r := mergeClamped G W s
    r.w≤W.length ∧ mergedPrice R G W s=splitCost R G W s r.w ∧
      (0<r.w→splitCost R G W s r.w≤splitCost R G W s ((r.w:Int)-1)) ∧
      (r.w<W.length→splitCost R G W s r.w≤splitCost R G W s ((r.w:Int)+1)) := by
  dsimp only
  let z := clampRank G W s
  let r := mergeClamped G W s
  have hz : z≤G.length+W.length := by dsimp [z,clampRank]; omega
  have hopt : Optimal G W z r := mergeTake_optimal G W z hsG hsW hz
  obtain ⟨hn,hg,hw,hc,hmin⟩ := hopt
  refine ⟨hw,?_,?_,?_⟩
  · change mergedPrice R G W s=splitCost R G W s r.w
    by_cases hl:s<0
    · have hzz : z=0 := by dsimp [z,clampRank]; omega
      have hww:r.w=0 := by omega
      have hgg:r.g=0 := by omega
      have hcc : r.cost=0 := by simp [hc,hww,hgg,pref_zero]
      unfold mergedPrice
      change r.cost+R*((s-(z:Int)).natAbs:Int)=splitCost R G W s r.w
      rw [hww,hcc,hzz]
      have hA : (s.natAbs:Int) = -s := by omega
      simp [splitCost,price_lo R G s (by omega),price_lo R W 0 (by omega),hA,Int.mul_comm,Int.mul_neg]
    · by_cases hh:(G.length+W.length:Nat)<s
      · have hzz : z=G.length+W.length := by dsimp [z,clampRank]; omega
        have hww:r.w=W.length := by omega
        have hgg:r.g=G.length := by omega
        unfold mergedPrice
        change r.cost+R*((s-(z:Int)).natAbs:Int)=splitCost R G W s r.w
        rw [hc,hzz,hww,hgg]
        have he:( (s-((G.length+W.length:Nat):Int)).natAbs:Int)=s-(G.length+W.length:Nat) := by omega
        rw [he]
        unfold splitCost
        rw [price_hi R G _ (by omega),price_inside R W _ (by omega) (by omega)]
        rw [show (W.length:Int).toNat=W.length by omega]
        simp only [Int.natCast_add,Int.mul_sub,Int.mul_add]
        omega
      · have hzz : (z:Int)=s := by dsimp [z,clampRank]; omega
        have h := optimal_value R G W z r ⟨hn,hg,hw,hc,hmin⟩
        rw [hzz] at h
        change r.cost+R*((s-(z:Int)).natAbs:Int)=splitCost R G W s r.w
        rw [hzz]
        simp [h]
  · change 0<r.w→_
    intro hp
    change splitCost R G W s (r.w:Int)≤splitCost R G W s ((r.w:Int)-1)
    by_cases hl:s<0
    · have hzz : z=0 := by dsimp [z,clampRank]; omega
      omega
    · by_cases hh:(G.length+W.length:Nat)<s
      · have hzz : z=G.length+W.length := by dsimp [z,clampRank]; omega
        have hww:r.w=W.length := by omega
        have hs := split_slope R G W s ((r.w:Int)-1)
        have h1:(r.w:Int)-1+1=r.w := by omega
        have h2 : (G.length:Int)≤s-((r.w:Int)-1)-1 := by omega
        have h3 : rank R G (s-((r.w:Int)-1)-1)=R := by simp [rank,h2,show ¬s-((r.w:Int)-1)-1<0 by omega]
        rw [h1,h3] at hs
        have h' := (rank_bounds R W hR hW ((r.w:Int)-1)).2
        omega
      · have hzz : (z:Int)=s := by dsimp [z,clampRank]; omega
        have h := optimal_neighbour_left R G W z r ⟨hn,hg,hw,hc,hmin⟩ hR hW hp
        rwa [hzz] at h
  · change r.w<W.length→_
    intro hp
    change splitCost R G W s (r.w:Int)≤splitCost R G W s ((r.w:Int)+1)
    by_cases hl:s<0
    · have hzz : z=0 := by dsimp [z,clampRank]; omega
      have hww:r.w=0 := by omega
      have hs := split_slope R G W s (r.w:Int)
      have hG' : rank R G (s-r.w-1)= -R := by simp [rank,show s-(r.w:Int)-1<0 by omega]
      rw [hG'] at hs
      have h' := (rank_bounds R W hR hW r.w).1
      omega
    · by_cases hh:(G.length+W.length:Nat)<s
      · have hzz : z=G.length+W.length := by dsimp [z,clampRank]; omega
        omega
      · have hzz : (z:Int)=s := by dsimp [z,clampRank]; omega
        have h := optimal_neighbour_right R G W z r ⟨hn,hg,hw,hc,hmin⟩ hR hW hp
        rwa [hzz] at h
def project (R:Int) (G W : List Int) (s:Int) (v:Nat) : Int × Nat :=
    let r := (mergeClamped G W s).w
    if v≤r then (price R G (s-v),0) else (mergedPrice R G W s-pref W v,v-r)
theorem project_correct (R:Int) (G W : List Int) (hR:0≤R)
    (hG:∀ v∈G,-R≤v∧v≤R) (hW:∀ v∈W,-R≤v∧v≤R)
    (hsG:G.Pairwise (·≤·)) (hsW:W.Pairwise (·≤·)) (s:Int) (v:Nat) (hv:v≤W.length) :
    let p := project R G W s v
    p.2≤v ∧ p.1=splitCost R G W s (v-p.2:Nat)-pref W v ∧
      ∀ j≤v, p.1≤splitCost R G W s (v-j:Nat)-pref W v := by
  have h := mergedPrice_neighbours R G W hR hG hW hsG hsW s
  dsimp only at h
  obtain ⟨hw,he,hprev,hnext⟩ := h
  let r := (mergeClamped G W s).w
  have hmin := fun j (hj:j≤v) => capped_min (splitCost R G W s) (split_convex R G W hR hG hW hsG hsW s) (r:Int) W.length v (v-j:Nat) (by omega) (by omega) (by omega)
    (fun h => hprev (by omega)) (fun h => hnext (by omega))
  dsimp only
  by_cases h : v≤r
  · have h' : v≤(mergeClamped G W s).w := h
    simp only [project,h',if_true,Prod.fst,Prod.snd,Nat.sub_zero,Nat.zero_le,true_and]
    have hvalue : price R G (s-v)=splitCost R G W s v-pref W v := by
      unfold splitCost
      rw [price_inside R W v (by omega) (by omega)]
      simp
    rw [hvalue]
    refine ⟨rfl,?_⟩
    intro j hj
    have h := hmin j hj
    rw [Int.min_eq_right (by omega)] at h
    omega
  · have h' : ¬v≤(mergeClamped G W s).w := h
    simp only [project,h',if_false,Prod.fst,Prod.snd]
    have hsub : v-(v-(mergeClamped G W s).w)=(mergeClamped G W s).w := by omega
    rw [hsub,he]
    refine ⟨by omega,rfl,?_⟩
    intro j hj
    have h := hmin j hj
    rw [Int.min_eq_left (by omega)] at h
    change splitCost R G W s (r:Int)-pref W v≤splitCost R G W s (v-j:Nat)-pref W v
    omega

theorem project_recover (R t H d k c F : Int) (G W : List Int) (hR:0≤R)
    (hG:∀ v∈G,-R≤v∧v≤R) (hW:∀ v∈W,-R≤v∧v≤R)
    (hsG:G.Pairwise (·≤·)) (hsW:W.Pairwise (·≤·)) (v:Nat) (hv:v≤W.length)
    (j:Nat) (hj:(project R G W (t-H-32) v).2=j)
    (hm:0≤t-H-(32+(v:Int)-(j:Int))) (hm2:t-H-(32+(v:Int)-(j:Int))≤G.length) :
    let u := 32+(v:Int)
    let b := u-(j:Int)
    let m := t-H-b
    let real := c+d*(k+b)+F+pref G m.toNat
    j≤v ∧ 32≤b ∧
    (project R G W (t-H-32) v).1 = pref G m.toNat + pref W (v-j)-pref W v ∧
    real+d*j +pref W (v-j)-pref W v = c+d*(k+u)+F+(project R G W (t-H-32) v).1 := by
  obtain ⟨hv',he,_⟩ := project_correct R G W hR hG hW hsG hsW (t-H-32) v hv
  rw [hj] at hv' he
  dsimp only
  have hm' : (t-H-32)-((v-j:Nat):Int) = t-H-(32+(v:Int)-(j:Int)) := by omega
  unfold splitCost at he
  rw [hm',price_inside R G _ hm hm2,price_inside R W _ (by omega) (by omega)] at he
  have he' : ((v-j:Nat):Int).toNat=(v-j) := by omega
  rw [he'] at he
  refine ⟨hv',by omega,he,?_⟩
  simp only [Int.mul_add,Int.mul_sub] at *
  omega
def sortedMerge (G W : List Int) : List Int := G.merge W (fun x y => decide (x≤y))
theorem sortedMerge_length (G W : List Int) : (sortedMerge G W).length=G.length+W.length := by
  exact List.length_merge _ _ _
theorem sortedMerge_order (G W : List Int) (hG:G.Pairwise (·≤·)) (hW:W.Pairwise (·≤·)) :
    (sortedMerge G W).Pairwise (·≤·) := by
  have h := List.sorted_merge (le:=fun (a b:Int)=>decide (a≤b))
    (by intro a b c h1 h2; simp at h1 h2 ⊢; omega)
    (by intro a b; simp; omega) G W (by simpa using hG) (by simpa using hW)
  simpa [sortedMerge] using h
theorem sortedMerge_bound (R : Int) (G W : List Int)
    (hG:∀ v∈G,-R≤v∧v≤R) (hW:∀ v∈W,-R≤v∧v≤R) :
    ∀ v∈sortedMerge G W,-R≤v∧v≤R := by
  intro v hv
  have hm : v∈G ∨ v∈W := List.mem_merge.mp hv
  rcases hm with h|h
  · exact hG v h
  · exact hW v h
theorem sortedMerge_nil (G : List Int) : sortedMerge G []=G := by
  cases G with
  | nil => simp [sortedMerge,List.merge.eq_1]
  | cons g G => exact List.merge.eq_2 (g::G) _ (by simp)
theorem mergeTake_cost (G W : List Int) (s:Nat) : (mergeTake s G W).cost=pref (sortedMerge G W) s := by
  induction s generalizing G W with
  | zero => simp [mergeTake,pref_zero]
  | succ s ih =>
    cases G with
    | nil =>
      cases W with
      | nil => simp [mergeTake,pref,sortedMerge,List.merge.eq_1]
      | cons w W =>
        simp only [mergeTake,addNew,sortedMerge,List.merge.eq_1,pref_cons]
        rw [ih]
        simp [sortedMerge,List.merge.eq_1,Int.add_comm]
    | cons g G =>
      cases W with
      | nil =>
        simp only [mergeTake,addOld,sortedMerge_nil,pref_cons]
        rw [ih,sortedMerge_nil]
        omega
      | cons w W =>
        by_cases h:g≤w
        · simp only [mergeTake,addOld,h,if_true,sortedMerge,List.merge.eq_3,decide_eq_true_eq,pref_cons]
          rw [ih]; simp [sortedMerge,Int.add_comm]
        · simp only [mergeTake,addNew,h,if_false,sortedMerge,List.merge.eq_3,decide_eq_true_eq,pref_cons]
          rw [ih]; simp [sortedMerge,Int.add_comm]
theorem mergedPrice_eq (R:Int) (G W : List Int) (s:Int) :
    mergedPrice R G W s=price R (sortedMerge G W) s := by
  unfold mergedPrice mergeClamped clampRank
  rw [mergeTake_cost]
  by_cases hl:s<0
  · have h0:s.toNat=0 := by omega
    rw [h0,price_lo R _ _ (by omega)]
    simp [pref_zero,show (s.natAbs:Int) = -s by omega,Int.mul_neg,Int.mul_comm]
  · by_cases hh:(G.length+W.length:Nat)≤s
    · have he:min s.toNat (G.length+W.length)=G.length+W.length := by omega
      rw [he,price_hi R _ _ (by rw [sortedMerge_length]; omega),sortedMerge_length]
      rw [show ( (s-((G.length+W.length:Nat):Int)).natAbs:Int)=s-(G.length+W.length:Nat) by omega]
    · have he:min s.toNat (G.length+W.length)=s.toNat := by omega
      rw [he,price_inside R _ s (by omega) (by rw [sortedMerge_length]; omega)]
      have h : (s.toNat:Int)=s := by omega
      simp [h]
theorem pref_take (xs:List Int) (v j:Nat) (hj:j≤v) :
    pref (xs.take v) j=pref xs j := by
  rw [pref,pref,List.take_take,Nat.min_eq_left hj]
theorem splitCost_truncated (R:Int) (G W:List Int) (s:Int) (v j:Nat) (hj:j≤v) (hv:v≤W.length):
    splitCost R G (W.take v) s j=splitCost R G W s j := by
  unfold splitCost
  have hl : (W.take v).length=v := by rw [List.length_take,Nat.min_eq_left hv]
  rw [price_inside R (W.take v) j (by omega) (by omega),price_inside R W j (by omega) (by omega)]
  have h : (j:Int).toNat=j := by omega
  simp [h,pref_take W v j hj]
theorem project_as_merge (R:Int) (G W:List Int) (hR:0≤R)
    (hG:∀ v∈G,-R≤v∧v≤R) (hW:∀ v∈W,-R≤v∧v≤R)
    (hsG:G.Pairwise (·≤·)) (hsW:W.Pairwise (·≤·)) (s:Int) (v:Nat) (hv:v≤W.length) :
    (project R G W s v).1=price R (sortedMerge G (W.take v)) s-pref W v := by
  let V := W.take v
  have hl : V.length=v := by dsimp [V]; rw [List.length_take,Nat.min_eq_left hv]
  have hV : ∀ z∈V,-R≤z∧z≤R := by intro z hz; exact hW z ((List.take_sublist v W).subset hz)
  have hsort:V.Pairwise (·≤·) := hsW.take
  have hp := project_correct R G W hR hG hW hsG hsW s v hv
  have hq := project_correct R G V hR hG hV hsG hsort s v (by omega)
  dsimp only at hp hq
  obtain ⟨hp1,hp2,hp3⟩ := hp
  obtain ⟨hq1,hq2,hq3⟩ := hq
  have hr := mergedPrice_neighbours R G V hR hG hV hsG hsort s
  dsimp only at hr
  obtain ⟨hr1,hr2,hr3,hr4⟩ := hr
  let r := (mergeClamped G V s).w
  have hrv : r≤v := by omega
  have hVprice : price R (sortedMerge G V) s=splitCost R G W s (r:Int) := by
    rw [←mergedPrice_eq,hr2]
    change splitCost R G V s r=splitCost R G W s r
    exact splitCost_truncated R G W s v r hrv hv
  have h1 := hp3 (v-r) (by omega)
  rw [show v-(v-r)=r by omega,←hVprice] at h1
  let p := (project R G W s v).2
  have h2 := capped_min (splitCost R G V s) (split_convex R G V hR hG hV hsG hsort s)
    (r:Int) V.length v (v-p:Nat) (by omega) (by omega) (by omega)
    (fun h => hr3 (by omega)) (fun h => hr4 (by omega))
  rw [Int.min_eq_left (by omega)] at h2
  rw [show splitCost R G V s (v-p:Nat)=splitCost R G W s (v-p:Nat) from splitCost_truncated R G W s v (v-p) (by omega) hv] at h2
  change splitCost R G V s r≤_ at h2
  rw [splitCost_truncated R G W s v r hrv hv,←hVprice] at h2
  change (project R G W s v).1=splitCost R G W s (v-p:Nat)-pref W v at hp2
  change (project R G W s v).1=price R (sortedMerge G V) s-pref W v
  have h1' : (project R G W s v).1≤price R (sortedMerge G V) s-pref W v := h1
  omega

end AFProject

namespace AFFixed
open P2775Temporal.Scan
open P2775Temporal.AFBridge
abbrev State := P2775Temporal.AFBridge.State
def stock (v : State) : Int := v.a+v.l
def paid (r : Layer) (p : Pick) : Int := (r.realHole.toNat:Int)+p.m
def charge (r : Layer) (p : Pick) : Int := ((r.side.take p.m).sum:Int)+4*p.stop
structure Saturated (r : Layer) (t : State) (p : Pick) : Prop where
  legal : LegalAF r t p (greedy r t p)
  spend : greedy r t p=1+(p.stop:Int)
  release : p.y=1+p.stop
  positive : 0<(P2775Temporal.AFBridge.out r t p (greedy r t p)).b
theorem fixed_step (r : Layer) (t : State) (p : Pick) (h : Saturated r t p) :
    let u := P2775Temporal.AFBridge.out r t p (greedy r t p)
    stock u=stock t ∧ u.b=t.b-paid r p ∧
      (fee r p (greedy r t p):Int)=charge r p ∧
      P2775Temporal.AFBridge.cut u = stock t+u.b := by
  have hsp := h.spend
  have hy : (p.y:Int)=1+(p.stop:Int) := by have h' := h.release; omega
  have hb := h.positive
  have hp := h.legal.bit
  have hq : p.stop=0 ∨ p.stop=1 := by omega
  have hbal : balance r t p (greedy r t p) = paid r p-t.b := by unfold balance paid; omega
  have hneg : balance r t p (greedy r t p)<0 := by
    simp only [P2775Temporal.AFBridge.out] at hb
    omega
  have hmax : max 0 (balance r t p (greedy r t p))=0 := by omega
  have hm : max 0 (-(balance r t p (greedy r t p)))=t.b-paid r p := by omega
  have hf : ¬ (greedy r t p<1+(p.stop:Int)) := by omega
  dsimp only
  rw [show (P2775Temporal.AFBridge.out r t p (greedy r t p)) =
      ⟨t.a-(greedy r t p)+(if p.stop=1 then t.l else 0),
      (p.y:Int)+(if p.stop=1 then 0 else t.l),t.b-paid r p⟩ by
      simp [P2775Temporal.AFBridge.out,hmax,hm]]
  rcases hq with hq|hq
  · have hyy:p.y=1 := by have h := h.release; omega
    simp [stock,fee,charge,P2775Temporal.AFBridge.cut,hq,hyy,hsp,hf]
    omega
  · have hyy:p.y=2 := by have h := h.release; omega
    simp [stock,fee,charge,P2775Temporal.AFBridge.cut,hq,hyy,hsp,hf]
    omega
def totalPaid : List (Layer × Pick) → Int
  | [] => 0
  | (r,p)::xs => paid r p+totalPaid xs
def absFee (pos:Int) : List (Layer × Pick) → Int
  | [] => 0
  | (r,p)::xs => pos*paid r p+charge r p+absFee (pos+1) xs
theorem absFee_shift (pos d : Int) (xs:List (Layer × Pick)) :
    absFee (pos+d) xs=absFee pos xs+d*totalPaid xs := by
  induction xs generalizing pos with
  | nil => simp [absFee,totalPaid]
  | cons x xs ih =>
    obtain ⟨r,p⟩ := x
    simp only [absFee,totalPaid,Int.add_mul,Int.mul_add]
    rw [show pos+d+1=(pos+1)+d by omega,ih]
    omega
inductive SatRun : State → List (Layer×Pick) → State → Int → Prop where
  | nil {t} : SatRun t [] t 0
  | cons {t r p xs u n} : Saturated r t p →
      SatRun (P2775Temporal.AFBridge.out r t p (greedy r t p)) xs u n →
      SatRun t ((r,p)::xs) u ((fee r p (greedy r t p):Int)+P2775Temporal.AFBridge.cut (P2775Temporal.AFBridge.out r t p (greedy r t p))+n)
theorem fixed_prefix (t u : State) (xs : List (Layer×Pick)) (n:Int)
    (g:SatRun t xs u n) :
    stock u=stock t ∧ u.b=t.b-totalPaid xs ∧
    n=(xs.length:Int)*(stock t+u.b)+absFee 0 xs := by
  induction g with
  | nil => simp [totalPaid,absFee]
  | @cons t r p xs u n h _ ih =>
    let v := P2775Temporal.AFBridge.out r t p (greedy r t p)
    obtain ⟨hm,hb,hc,hd⟩ := fixed_step r t p h
    change stock v=stock t at hm
    change v.b=t.b-paid r p at hb
    change P2775Temporal.AFBridge.cut v=stock t+v.b at hd
    obtain ⟨h1,h2,h3⟩ := ih
    change stock u=stock v at h1
    change u.b=v.b-totalPaid xs at h2
    change n=(xs.length:Int)*(stock v+u.b)+absFee 0 xs at h3
    simp only [totalPaid,absFee,List.length_cons,Int.natCast_succ,Int.zero_mul,Int.zero_add]
    refine ⟨by omega,by omega,?_⟩
    have hs := absFee_shift 0 1 xs
    simp only [Int.zero_add,Int.one_mul] at hs
    change (fee r p (greedy r t p):Int)+P2775Temporal.AFBridge.cut v+n=
      ((xs.length:Int)+1)*(stock t+u.b)+(charge r p+absFee 1 xs)
    rw [hc,hd,h3,hm,hs,Int.add_mul,Int.one_mul]
    omega
end AFFixed


#print axioms AFProject.pref_zero
#print axioms AFProject.pref_cons
#print axioms AFProject.pref_next_ge
#print axioms AFProject.addOld_opt
#print axioms AFProject.addNew_opt
#print axioms AFProject.mergeTake_optimal
#print axioms AFProject.price_lo
#print axioms AFProject.price_hi
#print axioms AFProject.price_inside
#print axioms AFProject.pref_next
#print axioms AFProject.price_slope
#print axioms AFProject.rank_bounds
#print axioms AFProject.rank_mono
#print axioms AFProject.price_convex
#print axioms AFProject.split_slope
#print axioms AFProject.split_convex
#print axioms AFProject.noninc_nat
#print axioms AFProject.noninc_range
#print axioms AFProject.nondec_range
#print axioms AFProject.convex_left
#print axioms AFProject.convex_right
#print axioms AFProject.capped_min
#print axioms AFProject.optimal_value
#print axioms AFProject.optimal_neighbour_left
#print axioms AFProject.optimal_neighbour_right
#print axioms AFProject.mergedPrice_neighbours
#print axioms AFProject.project_correct
#print axioms AFProject.project_recover
#print axioms AFProject.sortedMerge_length
#print axioms AFProject.sortedMerge_order
#print axioms AFProject.sortedMerge_bound
#print axioms AFProject.sortedMerge_nil
#print axioms AFProject.mergeTake_cost
#print axioms AFProject.mergedPrice_eq
#print axioms AFProject.pref_take
#print axioms AFProject.splitCost_truncated
#print axioms AFProject.project_as_merge
#print axioms AFFixed.fixed_step
#print axioms AFFixed.absFee_shift
#print axioms AFFixed.fixed_prefix
