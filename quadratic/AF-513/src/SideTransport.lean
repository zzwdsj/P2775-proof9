import SideWires
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

variable {C : Region}

theorem Routing.side_exchange (route : Routing T y P J M) (pk : Good T y P) (vy : T.valid y)
    (del : Delta A B p) (va : ValidHoles T.cutTree A) (vb : ValidHoles T.cutTree B)
    (vj : ValidHoles T.cutTree J)
    (side : ∀ x, T.valid x → C x=true → SideAt T y r x)
    (before : ∀ x, C x=true → J x=B x)
    (same : ∀ x, J x=true → C x≠true → H x=true)
    (chosen : (points T H C).Perm
      (groupChoice T A C (ascent T y r) (volume T B C)).holes) :
    ∃ Q N, Good T y Q ∧ layers Q=layers P ∧ Routing T y Q H N ∧
      (groupChoice T A C (ascent T y r) (volume T B C)).fee + travel T N ≤
      cost (groupToll T C (ascent T y r)) p + travel T M := by
  obtain ⟨L,R,old,part,price⟩ := route.batch C false
  have info : ∀ W, Routing T y P J (W++R) → WireBatch C false W R →
      (origins W).Nodup ∧ origins W ⊆ points T B C ∧ ∀ e∈W, SideAt T y r e.1.2 := by
    intro W rt batch
    obtain ⟨nd,sub⟩ := batch.used rt vj (by
      intro e me can
      simp only [CanSend,(batch.inside _ me).1,Bool.false_eq_true,if_false] at can
      exact can.1)
    refine ⟨nd,?_,?_⟩
    · intro x mx
      obtain ⟨vx,a⟩ := List.mem_filter.mp (sub mx)
      obtain ⟨b,c⟩ := (Bool.and_eq_true _ _).mp a
      exact List.mem_filter.mpr ⟨vx,(Bool.and_eq_true _ _).mpr ⟨(before _ c).symm.trans b,c⟩⟩
    · intro e me
      have a : e.1.2∈origins W := List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,me,rfl⟩,rfl⟩
      exact side _ (List.mem_filter.mp (sub a)).1 (batch.inside _ me).2
  let best := groupChoice T A C (ascent T y r) (volume T B C)
  by_cases localPay : ∃ e∈L, (r,e.2)∈P
  · obtain ⟨⟨⟨flag,x⟩,z⟩,me,mz⟩ := localPay
    have eq : flag=false := (part.inside _ me).1
    subst flag
    obtain ⟨S,perm⟩ := pull_front me
    have now := old.perm (perm.append_right R)
    have cut : WireBatch C false (((false,x),z)::S) R :=
      ⟨fun _ m => part.inside _ (perm.mem_iff.mpr m),part.outside⟩
    obtain ⟨nd,sub,good⟩ := info _ now cut
    have park : Parking T.cutTree (ascent T y) (T.dep y) r z := (pk.1 _ mz).2
    obtain ⟨i,j,rest,take,ni,len,pj,_,_,bound,_⟩ :=
      del.nearest_park (x:=x) (xs:=origins S) va vb (ascent_spine vy) park side nd sub
    have used : i::rest ⊆ points T H C := by
      rw [← take]
      exact List.Subset.trans (List.take_subset _ _) chosen.symm.subset
    obtain ⟨W,src,dst,fee⟩ := SideAt.reprice (L:=S) (H:=H) (xs:=rest) vy pk side
      (fun _ m => good _ (.tail _ m)) (park_alone now pk mz)
      (fun _ m => used (.tail _ m)) (by simpa [origins] using len)
    have rr := cut.refill_side (M:=((false,i),z)::W) now vy vj side same ni used
      (by simp only [List.map_cons,src]) (by simp only [List.map_cons,dst])
    obtain ⟨Q,sw⟩ := new_park vy pk mz pj
    have bill := sw.travel_eq rr (b:=(false,i)) (.head _)
    refine ⟨_,_,sw.fresh,sw.levels,sw.routing rr,?_⟩
    rw [travel_perm T perm] at price
    rw [travel_append] at bill
    have cons : ∀ x z W, travel T (((false,x),z)::W)=T.cutTree.distance x z+travel T W :=
      fun _ _ _ => rfl
    rw [cons] at price bill
    dsimp only at bill bound ⊢
    omega
  · obtain ⟨nd,sub,good⟩ := info _ old part
    let xs := best.holes.take (origins L).length
    have used : xs ⊆ points T H C := List.Subset.trans (List.take_subset _ _) chosen.symm.subset
    have nx : xs.Nodup := (List.take_sublist _ _).nodup
      (chosen.nodup_iff.mp (List.filter_sublist.nodup T.nd))
    have size : best.holes.length=volume T B C := (choice_shape T A C (ascent T y r)
      (volume_cap T B C)).2.1
    have len : xs.length=L.length := by
      rw [show xs=best.holes.take (origins L).length from rfl,List.length_take,size,
        Nat.min_eq_left (points_bound nd sub)]
      simp [origins]
    obtain ⟨W,src,dst,fee⟩ := SideAt.reprice vy pk side good (by
      intro z m
      obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
      exact ⟨(old.cover _).mp (by rw [List.map_append]; exact List.mem_append_left _ (List.mem_map.mpr ⟨_,me,rfl⟩)),fun h => localPay ⟨_,me,h⟩⟩) used len
    have bound := del.nearest_joint va vb C (ascent T y r) nd sub
    refine ⟨_,_,pk,rfl,part.refill_side old vy vj side same nx used src dst,?_⟩
    rw [travel_append]
    dsimp only [xs,best] at bound fee
    omega

#print axioms Routing.side_exchange

end P2775Temporal
