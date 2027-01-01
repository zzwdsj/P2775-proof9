import AFCausalSites
import AFSourceParking
namespace P2775Temporal.AFBridge

def parkStations {k D final : Nat} {ps : List Nat} (h:ParkingGeometry k D final ps) : AFParkGreedy.Stations :=
  ⟨ps.map (fun (p:Nat)=>(p:Int)),final,List.mem_map.mpr ⟨0,h.zero,rfl⟩,
    List.mem_map.mpr ⟨final,h.last,rfl⟩,by
      intro p m
      obtain ⟨q,qm,rfl⟩:=List.mem_map.mp m
      have b:=h.cap q qm
      omega⟩

theorem predecessor_furthest (ps : List Nat) (u : Nat) :
    (predecessor u ps:Int)=AFParkGreedy.furthest (ps.map fun (p:Nat)=>(p:Int)) u := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    simp only [predecessor,List.map_cons,AFParkGreedy.furthest]
    by_cases h:p≤u
    · have a:(p:Int)≤(u:Int):=by omega
      rw [if_pos h,if_pos a,←ih]
      omega
    · have a:¬(p:Int)≤(u:Int):=by omega
      rw [if_neg h,if_neg a,←ih]
      omega

theorem predecessor_truncate (ps : List Nat) {D final u : Nat}
    (h:∀ p∈ps,p≤final) (fd:final<D) :
    predecessor (min (D-1) u) ps=predecessor u ps := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    unfold predecessor
    have b:=h p (by simp)
    have e:=ih (fun q m=>h q (by simp [m]))
    have eq:p≤min (D-1) u ↔ p≤u:=by omega
    by_cases le:p≤u
    · simp [le,eq,e]
    · simp [le,eq,e]

theorem park_start_g {k D final : Nat} {ps : List Nat} (h:ParkingGeometry k D final ps)
    (a : Int) (ha:2≤a) :
    (parkStart D ps a.toNat:Int)=AFParkGreedy.g (parkStations h) k a 0 := by
  unfold parkStart
  rw [predecessor_truncate ps h.cap h.finalD,predecessor_furthest]
  change AFParkGreedy.furthest _ ((a.toNat-2:Nat):Int)=AFParkGreedy.furthest _ (a-2)
  congr 1
  omega

theorem park_next_g {k D final : Nat} {ps : List Nat} (h:ParkingGeometry k D final ps)
    (p : Nat) :
    (parkNext k D ps p:Int)=AFParkGreedy.next (parkStations h) k p := by
  unfold parkNext
  rw [predecessor_truncate ps h.cap h.finalD,predecessor_furthest]
  change AFParkGreedy.furthest _ ((p+k-3:Nat):Int)=AFParkGreedy.furthest _ ((p:Int)+k-3)
  congr 1
  have:=h.k8
  omega

theorem park_geom_gap {k D final : Nat} {ps : List Nat} (h:ParkingGeometry k D final ps) :
    AFParkGreedy.noBigGap (parkStations h) k := by
  intro p m pm
  change p∈ps.map (fun (q:Nat)=>(q:Int)) at m
  obtain ⟨q,qm,rfl⟩:=List.mem_map.mp m
  change (q:Int)<(final:Int) at pm
  obtain ⟨s,sm,qs,step⟩:=h.next q qm (by omega)
  exact ⟨s,List.mem_map.mpr ⟨s,sm,rfl⟩,by omega,by have:=h.k8;omega⟩

theorem park_seq_trajectory {k D final : Nat} {ps : List Nat} (h:ParkingGeometry k D final ps)
    (a : Int) (fuel p j0 : Nat) (eq:(p:Int)=AFParkGreedy.g (parkStations h) k a j0)
    (j : Nat) (jm:j<(parkSeq k D final ps fuel p).length) :
    ((parkSeq k D final ps fuel p)[j]?.map (fun (q:Nat)=>(q:Int)))=
      some (AFParkGreedy.g (parkStations h) k a (j0+j)) := by
  induction fuel generalizing p j0 j with
  | zero=>simp [parkSeq] at jm
  | succ fuel ih=>
    rw [parkSeq] at jm ⊢
    by_cases z:p=final
    · simp [z] at jm ⊢
      have e:j=0:=by omega
      subst j
      simpa [z] using eq
    · simp only [if_neg z] at jm ⊢
      cases j with
      | zero=>simp [eq]
      | succ j=>
        have hq:(parkNext k D ps p:Int)=AFParkGreedy.g (parkStations h) k a (j0+1) := by
          rw [park_next_g h,eq]
          rfl
        have len:j<(parkSeq k D final ps fuel (parkNext k D ps p)).length:=by simp at jm;omega
        simp only [List.getElem?_cons_succ]
        rw [ih (parkNext k D ps p) (j0+1) hq j len]
        congr 2
        omega

theorem park_row_trajectory {k D final : Nat} {ps : List Nat} (h:ParkingGeometry k D final ps)
    (a : Int) (ha:2≤a) (j : Nat) (jm:j<(parkRow k D final ps a.toNat).length) :
    ((parkRow k D final ps a.toNat)[j]?.map (fun (q:Nat)=>(q:Int)))=
      some (AFParkGreedy.g (parkStations h) k a j) := by
  unfold parkRow at *
  simpa using park_seq_trajectory h a (D+1) (parkStart D ps a.toNat) 0 (park_start_g h a ha) j jm

theorem park_seq_before_final {k D final : Nat} {ps : List Nat}
    (fuel p j : Nat) (jm:j+1<(parkSeq k D final ps fuel p).length) :
    ∀ q,(parkSeq k D final ps fuel p)[j]?=some q→q≠final := by
  induction fuel generalizing p j with
  | zero=>simp [parkSeq] at jm
  | succ fuel ih=>
    rw [parkSeq] at jm
    by_cases z:p=final
    · simp [z] at jm
    · simp only [if_neg z] at jm
      intro q eq
      rw [parkSeq,if_neg z] at eq
      cases j with
      | zero=>simp at eq; simpa [←eq] using z
      | succ j=>
        have e:j+1<(parkSeq k D final ps fuel (parkNext k D ps p)).length:=by simp at jm;omega
        exact ih (parkNext k D ps p) j e q (by simpa using eq)

#print axioms predecessor_furthest
#print axioms predecessor_truncate
#print axioms park_start_g
#print axioms park_next_g
#print axioms park_geom_gap
#print axioms park_seq_trajectory
#print axioms park_row_trajectory
#print axioms park_seq_before_final

theorem park_row_length_exact {k D final : Nat} {ps : List Nat} (h:ParkingGeometry k D final ps)
    (a : Int) (ha:2≤a) :
    let L:=(parkRow k D final ps a.toNat).length
    0<L ∧ AFParkGreedy.g (parkStations h) k a (L-1)=(final:Int) ∧
      (∀ j<L-1,AFParkGreedy.g (parkStations h) k a j<(final:Int)) ∧
      ∀ r,AFParkGreedy.realCount (parkStations h) k a r ↔ r≤L := by
  let row:=parkRow k D final ps a.toNat
  have last:row.getLast?=some final := (park_row_correct h a.toNat).1
  have nz:0<row.length := by
    cases e:row with
    | nil=>simp [e] at last
    | cons x xs=>simp
  have rd:row[row.length-1]?=some final := by rw [←List.getLast?_eq_getElem?]; exact last
  have eq:=park_row_trajectory h a ha (row.length-1) (by omega : row.length-1<row.length)
  change (row[row.length-1]?.map (fun (p:Nat)=>(p:Int)))=some _ at eq
  rw [rd] at eq
  have lastEq:AFParkGreedy.g (parkStations h) k a (row.length-1)=(final:Int) := (Option.some.inj eq).symm
  have bef:∀ j<row.length-1,AFParkGreedy.g (parkStations h) k a j<(final:Int) := by
    intro j jm
    have bound: j<row.length:=by omega
    obtain ⟨q,qr⟩:∃ q,row[j]?=some q:=⟨row[j]'bound,List.getElem?_eq_getElem bound⟩
    have ne:=park_seq_before_final (k:=k) (D:=D) (final:=final) (ps:=ps) (D+1) (parkStart D ps a.toNat) j
      (by change j+1<row.length;omega) q qr
    have e:=park_row_trajectory h a ha j bound
    change row[j]?.map (fun (p:Nat)=>(p:Int))=some _ at e
    rw [qr] at e
    have eq2: (q:Int)=AFParkGreedy.g (parkStations h) k a j := Option.some.inj e
    have g:AFParkGreedy.g (parkStations h) k a j≤(final:Int):=(AFParkGreedy.g_bound (parkStations h) k a j).2
    omega
  obtain ⟨m,mend,mfirst,real⟩:=AFSourceParking.finite_sequence_length (parkStations h) k a (by have:=h.k8;omega) (park_geom_gap h)
  have same:m=row.length-1 := by
    by_cases z:m<row.length-1
    · have e:=bef m z
      change AFParkGreedy.g (parkStations h) k a m=(final:Int) at mend
      omega
    · by_cases q:row.length-1<m
      · have e:=mfirst (row.length-1) q
        change AFParkGreedy.g (parkStations h) k a (row.length-1)<(final:Int) at e
        omega
      · omega
  refine ⟨nz,lastEq,bef,?_⟩
  intro r
  change AFParkGreedy.realCount (parkStations h) k a r ↔ r≤row.length
  rw [real r,same]
  omega

def makeParkSequence (k D final : Nat) (ps : List Nat) (a : Int) : List Int :=
  if 2≤a ∧ a<(k:Int) then (parkRow k D final ps a.toNat).map (fun (p:Nat)=>(p:Int)) else []

theorem make_park_sequence_exact {k D final : Nat} {ps : List Nat} (h:ParkingGeometry k D final ps)
    (a : Int) (ha:2≤a) (j : Nat) (jm:j<(makeParkSequence k D final ps a).length) :
    (makeParkSequence k D final ps a)[j]?=some (AFParkGreedy.g (parkStations h) k a j) := by
  unfold makeParkSequence at jm ⊢
  by_cases z:2≤a ∧ a<(k:Int)
  · rw [if_pos z] at jm ⊢
    rw [List.getElem?_map]
    apply park_row_trajectory h a ha j
    simpa using jm
  · simp [z] at jm

theorem make_park_sequence_length {k D final : Nat} {ps : List Nat} (h:ParkingGeometry k D final ps)
    (a : Int) (ha:2≤a) (ak:a<(k:Int)) (r : Nat) :
    AFParkGreedy.realCount (parkStations h) k a r ↔ r≤(makeParkSequence k D final ps a).length := by
  rw [makeParkSequence,if_pos ⟨ha,ak⟩,List.length_map]
  exact (park_row_length_exact h a ha).2.2.2 r

#print axioms park_row_length_exact
#print axioms make_park_sequence_exact
#print axioms make_park_sequence_length

end P2775Temporal.AFBridge