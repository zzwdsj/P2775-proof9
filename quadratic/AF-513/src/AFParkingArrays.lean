import AFParkingTrajectory
namespace P2775Temporal.AFBridge

def needReach (k : Nat) (row : List Nat) (q : Nat) : Nat :=
  if q=0 then k-1 else (row[q-1]?.getD 0)+k-1

def NeedIndexInv (k : Nat) (row : List Nat) (a : NeedState) :=
  a.q≤row.length ∧ a.rem=row.drop a.q ∧ a.reach=needReach k row a.q

theorem need_reach_step (k : Nat) (row : List Nat) (q p : Nat)
    (rd:row[q]?=some p) : needReach k row (q+1)=p+k-1 := by
  simp [needReach,rd]

theorem need_loop_exact (k cut : Nat) (row rem : List Nat) (q reach : Nat)
    (h:NeedIndexInv k row ⟨reach,q,rem⟩)
    (miss:∀ j<q,needReach k row j<cut)
    (cap:cut≤needReach k row row.length) :
    let z:=needUntil k cut reach q rem
    NeedIndexInv k row z ∧ cut≤z.reach ∧ ∀ j<z.q,needReach k row j<cut := by
  induction rem generalizing q reach with
  | nil=>
    have e:row.drop q=[]:=h.2.1.symm
    have eq:q=row.length:=by
      have p:=congrArg List.length e
      simp at p
      have b:=h.1
      change q≤row.length at b
      omega
    have rc:cut≤reach:=by
      have e:=h.2.2
      change reach=needReach k row q at e
      rw [eq] at e
      omega
    exact ⟨h,rc,miss⟩
  | cons p ps ih=>
    by_cases le:cut≤reach
    · rw [needUntil,if_pos le]
      exact ⟨h,le,miss⟩
    · have e:row.drop q=p::ps:=h.2.1.symm
      have ql:q<row.length:=by
        have v:=congrArg List.length e
        simp at v
        omega
      have rd:row[q]?=some p := by
        have z:=congrArg (fun l:List Nat=>l[0]?) e
        simp [List.getElem?_drop] at z
        exact z
      have dr:row.drop (q+1)=ps := by
        have z:=congrArg (List.drop 1) e
        simpa [List.drop_drop] using z
      have nh:NeedIndexInv k row ⟨p+k-1,q+1,ps⟩ := ⟨by change q+1≤row.length;omega,dr.symm,(need_reach_step k row q p rd).symm⟩
      have nm:∀ j<q+1,needReach k row j<cut := by
        intro j jm
        by_cases z:j=q
        · subst j
          have e:=h.2.2
          change reach=needReach k row q at e
          omega
        · exact miss j (by omega)
      simpa [needUntil,le] using ih (q+1) (p+k-1) nh nm

theorem fill_need_exact (k : Nat) (row cuts : List Nat) (a : NeedState)
    (inv:NeedIndexInv k row a)
    (sorted:cuts.Pairwise (·≤·))
    (cap:∀ c∈cuts,c≤needReach k row row.length)
    (miss:∀ c∈cuts,∀ j<a.q,needReach k row j<c) :
    let out:=(fillNeed k cuts a).1
    out.length=cuts.length ∧ ∀ i (hi:i<cuts.length),
      ∃ q≤row.length,out[i]?=some q ∧ cuts[i]≤needReach k row q ∧
        ∀ j<q,needReach k row j<cuts[i] := by
  induction cuts generalizing a with
  | nil=>simp [fillNeed]
  | cons c cuts ih=>
    let z:=needUntil k c a.reach a.q a.rem
    have e:=need_loop_exact k c row a.rem a.q a.reach inv (miss c (by simp)) (cap c (by simp))
    change NeedIndexInv k row z ∧ c≤z.reach ∧ (∀ j<z.q,needReach k row j<c) at e
    have sn:=List.pairwise_cons.mp sorted
    have nm:∀ c'∈cuts,∀ j<z.q,needReach k row j<c' := by
      intro c' cm j jm
      exact Nat.lt_of_lt_of_le (e.2.2 j jm) (sn.1 c' cm)
    have b:=ih z e.1 sn.2 (fun c m=>cap c (by simp [m])) nm
    let tail:=(fillNeed k cuts z).1
    change tail.length=cuts.length ∧ _ at b
    change (z.q::tail).length=(c::cuts).length ∧ _
    refine ⟨by simp [b.1],?_⟩
    intro i hi
    cases i with
    | zero=>
      have q:=e.1.1
      have eq:=e.1.2.2
      refine ⟨z.q,q,rfl,?_⟩
      exact ⟨by simpa [eq] using e.2.1,e.2.2⟩
    | succ i=>
      obtain ⟨q,qm,rd,le,mi⟩:=b.2 i (by simp at hi;omega)
      exact ⟨q,qm,rd,le,mi⟩

theorem need_reach_g {k D final : Nat} {ps : List Nat} (h:ParkingGeometry k D final ps)
    (q : Nat) (qm:q≤(parkRow k D final ps (k-1)).length) :
    (needReach k (parkRow k D final ps (k-1)) q:Int)=
      AFParkGreedy.reach (parkStations h) k ((k:Int)-1) q := by
  have a:2≤(k:Int)-1:=by have:=h.k8;omega
  cases q with
  | zero=>
    simp [needReach,AFParkGreedy.reach]
    have:=h.k8
    omega
  | succ q=>
    have eq:((k:Int)-1).toNat=k-1:=by have:=h.k8;omega
    have j:=park_row_trajectory h ((k:Int)-1) a q (by rwa [eq])
    rw [eq] at j
    let row:=parkRow k D final ps (k-1)
    have ql:q<row.length:=by change q<(parkRow k D final ps (k-1)).length;omega
    let x:=row[q]
    have rd:row[q]?=some x:=List.getElem?_eq_getElem ql
    change row[q]?.map (fun (p:Nat)=>(p:Int))=some _ at j
    rw [rd] at j
    have p:(x:Int)=AFParkGreedy.g (parkStations h) k ((k:Int)-1) q := Option.some.inj j
    change (needReach k row (q+1):Int)=_
    rw [need_reach_step k row q x rd]
    change ((x+k-1:Nat):Int)=AFParkGreedy.g (parkStations h) k ((k:Int)-1) q+k-1
    have:=h.k8
    omega

#print axioms need_reach_step
#print axioms need_loop_exact
#print axioms fill_need_exact
#print axioms need_reach_g

def parkingNeed (k D final : Nat) (ps cuts : List Nat) : List Nat :=
  let row:=parkRow k D final ps (k-1)
  (fillNeed k cuts ⟨k-1,0,row⟩).1

def makeParking (k D final : Nat) (ps cuts : List Nat) : Bridge.Parking :=
  ⟨k,fun i=>(parkingNeed k D final ps cuts)[i]?.getD 0,
    fun d=>predecessor d.toNat ps,makeParkSequence k D final ps⟩

theorem make_parking_last_bound (k D final : Nat) (ps cuts : List Nat) (d : Int) (hd:0≤d) :
    (makeParking k D final ps cuts).last d≤d := by
  have x:predecessor d.toNat ps≤d.toNat :=(predecessor_bound _ _).1
  change (predecessor d.toNat ps:Int)≤d
  omega

theorem make_parking_last_exact (k D final : Nat) (ps cuts : List Nat) (d : Int) (hd:0≤d) :
    (makeParking k D final ps cuts).last d=AFParkGreedy.furthest (ps.map fun (p:Nat)=>(p:Int)) d := by
  change (predecessor d.toNat ps:Int)=_
  rw [predecessor_furthest]
  congr 1
  omega

theorem make_parking_last_matches_array (k final : Nat) (gaps : List Nat) (hne:gaps≠[])
    (positive:∀ d∈gaps,1≤d) (u : Nat) (hu:u<gaps.sum) :
    let ps:=stationsFrom 0 gaps
    let arr:=sweepLast 0 gaps.sum 0 ps.tail
    arr[u]?.map (fun (p:Nat)=>(p:Int))=
      some ((makeParking k gaps.sum final ps (cutsFrom 0 gaps)).last u) := by
  have e:=(last_array_exact gaps hne positive).2 u hu
  dsimp only
  rw [e]
  rfl

theorem make_parking_sequence {k D final : Nat} {ps : List Nat} (h:ParkingGeometry k D final ps)
    (cuts : List Nat) (a : Int) (ha:2≤a) (j : Nat) (jm:j<((makeParking k D final ps cuts).seq a).length) :
    ((makeParking k D final ps cuts).seq a)[j]?=
      some (AFParkGreedy.g (parkStations h) ((makeParking k D final ps cuts).k) a j) :=
  make_park_sequence_exact h a ha j jm

theorem make_parking_need {k D final : Nat} {ps : List Nat} (h:ParkingGeometry k D final ps)
    (cuts : List Nat) (sorted:cuts.Pairwise (·≤·)) (cap:∀ c∈cuts,c≤D)
    (exit:D≤final+k-1) (i : Nat) (hi:i<cuts.length) :
    let p:=makeParking k D final ps cuts
    let q:=p.need i
    (cuts[i]:Int)≤AFParkGreedy.reach (parkStations h) p.k (p.k-1) q ∧
      ∀ j<q,¬(cuts[i]:Int)≤AFParkGreedy.reach (parkStations h) p.k (p.k-1) j := by
  let row:=parkRow k D final ps (k-1)
  have last:row.getLast?=some final:=(park_row_correct h (k-1)).1
  have len:0<row.length := by cases e:row with | nil=>simp [e] at last | cons x xs=>simp
  have rd:row[row.length-1]?=some final:=by rw [←List.getLast?_eq_getElem?];exact last
  have cr:needReach k row row.length=final+k-1 := by
    have e:row.length≠0:=by omega
    simp [needReach,e,rd]
  have inv:NeedIndexInv k row ⟨k-1,0,row⟩ := by simp [NeedIndexInv,needReach]
  have e:=fill_need_exact k row cuts ⟨k-1,0,row⟩ inv sorted (fun c m=>by rw [cr]; exact Nat.le_trans (cap c m) exit)
    (fun c _ j jm=>by change j<0 at jm;omega)
  obtain ⟨q,ql,qr,reach,minimum⟩:=e.2 i hi
  have eq: (makeParking k D final ps cuts).need i=q := by
    change ((fillNeed k cuts ⟨k-1,0,row⟩).1[i]?.getD 0)=q
    rw [qr];rfl
  dsimp only
  rw [eq]
  change (cuts[i]:Int)≤AFParkGreedy.reach (parkStations h) k ((k:Int)-1) q ∧
    ∀ j<q,¬(cuts[i]:Int)≤AFParkGreedy.reach (parkStations h) k ((k:Int)-1) j
  rw [←need_reach_g h q ql]
  refine ⟨?_,?_⟩
  · change (cuts[i]:Int)≤(needReach k row q:Int)
    omega
  · intro j jm
    have jj:j≤(parkRow k D final ps (k-1)).length := by change j≤row.length;omega
    rw [←need_reach_g h j jj]
    change ¬(cuts[i]:Int)≤(needReach k row j:Int)
    have m:=minimum j jm
    omega

#print axioms make_parking_last_bound
#print axioms make_parking_last_exact
#print axioms make_parking_last_matches_array
#print axioms make_parking_sequence
#print axioms make_parking_need

end P2775Temporal.AFBridge