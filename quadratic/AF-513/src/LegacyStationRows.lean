import StationInterface
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

variable {q : Option Nat} {c : List Nat}

theorem StationModes.cap (m : StationModes T y h P A q R c) (ax : Axis T y s h)
    (pk : Good T y P) (low : ∀ e∈P, e.1≤h) (span : h=0 ∨ RearSpan T y s h A) :
    R.length+c.length≤2 := by
  have d : Divide T y s h P [] := ⟨ax,pk,low,by simp [Good,ValidParks]⟩
  rw [m.size ax pk]
  exact d.at_most_two span

theorem StationModes.release_row (m : StationModes T y h P A q R c)
    (sp : RearSpan T y s h A) (ns : s≠T.root) (pk : Good T y P)
    (low : ∀ e∈P, e.1≤h) (va : ValidHoles T.cutTree A)
    (task : Before T y h P x) (flag : Bool) :
    (true,x)∈rowStock T y h P A (core T y h q++R) flag ↔
      ((level T y x<h ∧ h∈layers P) ↔ flag=true) := by
  have ax := sp.axis ns
  have d : Divide T y s h P [] := ⟨ax,pk,low,by simp [Good,ValidParks]⟩
  obtain ⟨pos,hi⟩ := d.before task
  have free : (true,x)∉(core T y h q++R).map Prod.fst := by
    intro used
    obtain ⟨⟨b,v⟩,mem,eq⟩ := List.mem_map.mp used
    change b=(true,x) at eq
    subst b
    have g := m.build ax pk va (.inr sp) low 0 0
    have t := (g.tasks.2 v).mp (List.mem_append_left _ (List.mem_map.mpr ⟨_,mem,rfl⟩))
    have z := sp.rear_release pk (x:=x) (v:=v) (g.pair _ mem).2 (d.before t).2
    omega
  have unlock : Unlocked T y P (true,x) ↔ level T y x<h ∧ h∈layers P := by
    constructor
    · rintro (bad|⟨j,mj,lt⟩)
      · contradiction
      change level T y x<j at lt
      have hj := d.layer mj
      have eq : j=h := Nat.le_antisymm hj (Nat.le_of_not_lt fun l => by
        have := sp.layers_only pk mj l
        omega)
      exact ⟨by omega,eq ▸ mj⟩
    · exact fun ⟨l,t⟩ => .inr ⟨h,t,l⟩
  rw [(row_ok ax pk va _ flag).2,StockTest,unlock]
  exact and_iff_right free |>.trans (and_iff_right (show RearStock T y h P A (true,x)
    from ⟨hi,.inr task⟩))

theorem StationModes.y_row (m : StationModes T y h P A q R c)
    (ax : Axis T y s h) (pk : Good T y P) (va : ValidHoles T.cutTree A)
    (zero : level T y x=0) (flag : Bool) :
    (true,x)∈rowStock T y h P A (core T y h q++R) flag ↔
      q≠some x ∧ (true,x)∉R.map Prod.fst ∧ A x=true ∧ (P≠[] ↔ flag=true) := by
  have used : (true,x)∈(core T y h q).map Prod.fst ↔ q=some x := by
    constructor
    · intro mem
      obtain ⟨e,me,rfl'⟩ := List.mem_map.mp mem
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp me
      cases q with
      | none => simp [supplyHome,Own] at rfl'
      | some z =>
        simp only [supplyHome] at rfl'
        split at rfl' <;> simp_all only [Own,Prod.mk.injEq,Bool.false_eq_true,false_and,
          true_and,Option.some.injEq]
    · rintro rfl
      have mm := core_member (by decide : 0<2) (m.support _ rfl).1 T y (some x)
      exact List.mem_map.mpr ⟨_,mm,by simp [supplyHome]⟩
  have unlock : Unlocked T y P (true,x) ↔ P≠[] := by
    constructor
    · rintro (bad|⟨j,mj,_⟩) e
      · contradiction
      · simp [e,layers] at mj
    · intro non
      obtain ⟨e,t,rfl⟩ := List.exists_cons_of_ne_nil non
      exact .inr ⟨_,List.mem_map.mpr ⟨_,.head _,rfl⟩,by
        change level T y x<e.1
        rw [zero]; exact (pk.1 e (.head _)).1⟩
  rw [(row_ok ax pk va _ flag).2,StockTest,unlock]
  have no : ¬Before T y h P x := by
    rintro (⟨i,lo,hi,eq⟩|park)
    · have e : level T y (ascent T y i)=i := spine_project (ascent_spine ax.vy) (Nat.le_trans hi ax.bound)
      rw [eq,e] at zero; omega
    · obtain ⟨e,me,rfl⟩ := List.mem_map.mp park
      have proj : level T y e.2=e.1 := parking_projection (ascent_spine ax.vy) (pk.1 _ me).2
      have := (pk.1 _ me).1
      omega
  simp [RearStock,zero,no,used,and_assoc]

#print axioms StationModes.cap
#print axioms StationModes.release_row
#print axioms StationModes.y_row

end P2775Temporal
