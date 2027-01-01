import ArithmeticParking
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

theorem direct_rows (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) :
    rowStock T s 0 [] A [] true=[] ∧
    (rowStock T s 0 [] A [] false).Perm ((rearPoints T s A).map (Prod.mk true)) := by
  have ax : Axis T s s 0 := ⟨vs,Nat.zero_le _,rfl,ns⟩
  have pk : Good T s [] := by simp [Good,ValidParks]
  have test (f : Bool) (b : Bool) (x : Nat) :
      (b,x)∈rowStock T s 0 [] A [] f ↔ b=true ∧ x∈rearPoints T s A ∧ f=false := by
    rw [(row_ok ax pk va [] f).2,rear_points vs ns va]
    have none : ¬Before T s 0 [] x := by simp [Before]; intros; omega
    cases b <;> cases f <;> simp [StockTest,RearStock,Unlocked,layers,none] <;> omega
  constructor
  · apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨b,x⟩ m
    exact Bool.noConfusion ((test _ _ _).mp m).2.2
  · apply supply_perm (row_ok ax pk va [] false).1
    · have nd : (rearPoints T s A).Nodup := List.filter_sublist.nodup T.nd
      exact List.pairwise_map.mpr (nd.imp fun ne e => ne (congrArg Prod.snd e))
    · rintro ⟨b,x⟩
      rw [test]
      cases b <;> simp

theorem direct_price (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A)
    {l : Nat} (cap : l≤(rearPoints T s A).length) :
    (pickStock T s s 0 [] A [] false l).length=l ∧
    depthSum T s (pickStock T s s 0 [] A [] false l) + l=lockedPrice T s A l := by
  let f := T.cutTree.distance s
  let v := rearPoints T s A
  have perm : (rates T s (rowStock T s 0 [] A [] false)).Perm (v.map f) := by
    have p := (((direct_rows vs ns va).2).map Prod.snd).map f
    simpa [rates,v,f,List.map_map,Function.comp_def] using p
  have b : l≤(v.map f).length := by simpa [v] using cap
  refine ⟨(rank_bill perm l).mpr b,?_⟩
  have ord : ((nearest f v).map f).Pairwise (fun x y => x≤y) :=
    List.pairwise_map.mpr (nearest_order f v)
  have e := sorted_bill ord ((nearest_perm f v).map f) b
  rw [pickStock,stock_bill perm b,← e]
  simp [weight,lockedPrice,List.map_take,f,v,Function.comp_def]

theorem direct_station (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A)
    {l j : Nat} :
    StationCost T s s 0 [] A k l j n ↔
    k=0 ∧ j=0 ∧ l≤(rearPoints T s A).length ∧ n+l=lockedPrice T s A l := by
  have ax : Axis T s s 0 := ⟨vs,Nat.zero_le _,rfl,ns⟩
  have pk : Good T s [] := by simp [Good,ValidParks]
  have empty (k : Nat) : pickStock T s s 0 [] A [] true k=[] := by
    rw [pickStock,(direct_rows vs ns va).1]; simp [rankStock]
  have e : core T s 0 none=[] := rfl
  constructor
  · rintro ⟨q,R,c,m,a,b,lent,price⟩
    have size := m.size ax pk
    simp at size
    obtain ⟨rfl,rfl⟩ := size
    have no : q=none := by
      cases q with
      | none => rfl
      | some x => have := (m.support x rfl).1; omega
    subst q
    simp only [e,List.nil_append,empty,List.length_nil] at a b price lent
    have len := (direct_rows vs ns va).2.length_eq
    rw [List.length_map] at len
    have cap : l≤(rearPoints T s A).length := by
      rw [pickStock,List.length_take,(rank_perm _ _ _).length_eq,len] at b; omega
    have g := (direct_price vs ns va cap).2
    simp only [rearPrice,show travel T []=0 from rfl,show depthSum T s []=0 from rfl,
      show weight (T.cutTree.distance s) []=0 from rfl,Nat.zero_add,Nat.add_zero] at price
    exact ⟨a.symm,lent.symm,cap,by omega⟩
  · rintro ⟨rfl,rfl,cap,eq⟩
    obtain ⟨len,fee⟩ := direct_price vs ns va cap
    have m : StationModes T s 0 [] A none [] [] := by
      constructor <;> simp [Covers,Supported,e]
    exact ⟨none,[],[],m,rfl,len,rfl,by
      simp only [e,List.nil_append,empty,rearPrice,show travel T []=0 from rfl,
        show depthSum T s []=0 from rfl,show weight (T.cutTree.distance s) []=0 from rfl,
        Nat.zero_add,Nat.add_zero]
      omega⟩

#print axioms direct_rows
#print axioms direct_price
#print axioms direct_station

end P2775Temporal
