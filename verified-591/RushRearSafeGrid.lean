import RushRearSafePay
namespace P2775Temporal.Scan.FinalIntegration.RushRearSafe
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

variable {M B n : Nat} {rs : List Layer} {d : Grid}

inductive Guard (a : ForwardTables) (d : Grid) : Op → Prop where
  | test (s t) : Guard a d (.test s t)
  | calc (s) {xs} : Covers Machine xs → Guard a d (.calc s xs)
  | ready {i : Nat} : Index i (cppPrefix d.ready).length →
      Guard a d (.read "A" i ((cppPrefix d.ready)[i]?.getD 0))
  | locked {i : Nat} : Index i (cppPrefix d.locked).length →
      Guard a d (.read "L" i ((cppPrefix d.locked)[i]?.getD 0))
  | lb {t : EntryState} : 80≤a.n → (∀ c∈operands 0 t, c.valid a) →
      Machine (a.read 0 t) → Guard a d (probeLB a 0 t)

theorem tests (ok : GridSafe a rs M d) (loc : Located a n 1 rs)
    (width : M≤n) (c : d.c≤n) (alloc : B<infCost → 80≤a.n)
    {k : Nat} (mk : k∈d.as) :
    Covers (Guard a d) (outer d M B k).1 ∧
    ∀ l∈d.ls, Machine ((k:Int)+l) ∧ Covers (Guard a d) (inner d a M B k l).1 := by
  obtain ⟨u,v,w,h⟩ := ok.2.2.2 k mk
  have ix := (ok.1.2 k mk).1
  constructor
  · rw [outer]
    split
    · simp only [cons,nil,and_true]
      exact ⟨.test ..,.ready ix,.calc _ (by simp only [cons,nil,and_true,Machine]; omega),.test ..⟩
    · exact cons.mpr ⟨.test ..,nil⟩
  intro l ml
  obtain ⟨sum,val,item,guard⟩ := h l ml
  have iy := (ok.2.1.2 l ml).1
  refine ⟨by unfold Machine; omega,?_⟩
  have vo : Covers (Guard a d) (valOps d k l) := by
    simp only [valOps,cons,nil,and_true]
    exact ⟨.ready ix,.locked iy,.calc _ (by simp only [cons,nil,and_true,Machine]; omega)⟩
  rw [inner]
  split
  · rename_i small
    have es : Covers (Guard a d) ([.test "a+l<M" true] ++ valOps d k l ++
        [.calc "+a+l+c" [d.val k l+k,d.val k l+k+l,(d.item k l).2],
         .test "<=budget" (decide ((d.item k l).2≤B))]) :=
      cat.mpr ⟨cat.mpr ⟨cons.mpr ⟨.test ..,nil⟩,vo⟩,cons.mpr ⟨.calc _
        (by simp only [cons,nil,and_true,Machine]; omega),cons.mpr ⟨.test ..,nil⟩⟩⟩
    dsimp only
    split
    · refine cat.mpr ⟨cat.mpr ⟨es,vo⟩,?_⟩
      have col : CppColumns n (d.item k l).1 := by
        simp only [CppColumns,Grid.item,right,left]; omega
      have eq := (loc.at_row _ col).2
      have lt := (guard small).2.1
      rw [← eq] at lt
      unfold infCost at lt
      rw [gate]
      split
      · rename_i bud
        simp only [cons,nil,and_true]
        exact ⟨.test ..,.lb (alloc bud) (guard small).1 (by unfold Machine; omega),
          .calc _ (by simp only [cons,nil,and_true,Machine]; omega),.test ..⟩
      · exact cons.mpr ⟨.test ..,nil⟩
    · exact es
  · exact cons.mpr ⟨.test ..,nil⟩

inductive OfferStep (M H D : Nat) : TraceFinal.Instr → Prop where
  | test (s t) : OfferStep M H D (.note (.test s t))
  | calc (s) {xs} : Covers Machine xs → OfferStep M H D (.note (.calc s xs))
  | holes : Index 1 (D+2) → Machine H → OfferStep M H D (.note (.read "holes" 1 H))
  | store {x : Item} : Index (initId M x.1) (6*M*M) → x.2<infCost → OfferStep M H D (.store x)

theorem offer_ops {H D : Nat} {x : Item}
    (size : M≤999) (hd : D≤999) (hh : H≤999)
    (ha : x.1.a≤3999) (hl : x.1.l≤3999) (hb : -2≤x.1.b ∧ x.1.b≤0)
    (val : x.2≤20008000) (B : Nat) :
    Covers (OfferStep M H D) (offer M H B x) := by
  have bit : x.1.need.toNat≤1 := by cases x.1.need <;> decide
  have cl : left x.1≤2 := by unfold left; omega
  have sz := Nat.mul_le_mul (show 6*M≤5994 by omega) size
  unfold offer
  dsimp only
  refine cat.mpr ⟨cons.mpr ⟨.calc _ (by simp only [cons,nil,and_true,Machine]; omega),
    cons.mpr ⟨.test ..,nil⟩⟩,?_⟩
  split
  · exact nil
  · rename_i width
    refine cat.mpr ⟨cons.mpr ⟨.holes (by unfold Index; omega) (by unfold Machine; omega),
      cons.mpr ⟨.test ..,nil⟩⟩,?_⟩
    split
    · exact nil
    · refine cat.mpr ⟨cons.mpr ⟨?_,cons.mpr ⟨.test ..,nil⟩⟩,?_⟩
      · exact .calc _ (by simp only [cons,nil,and_true,Machine]; omega)
      split
      · exact nil
      · have addr := P2775Temporal.Scan.init_slots (M:=M) (t:=x.1) (by unfold InBox; omega)
        have r := Nat.mul_le_mul (show 2*left x.1+x.1.need.toNat≤5 by omega) size
        have q := Nat.mul_le_mul (show (2*left x.1+x.1.need.toNat)*M+x.1.a≤5999 by omega) size
        refine cat.mpr ⟨cons.mpr ⟨.calc _ ?_,cons.mpr ⟨.calc _ ?_,nil⟩⟩,
          cons.mpr ⟨.store (by unfold Index; omega) (by unfold infCost; omega),nil⟩⟩
        · simp only [cons,nil,and_true,Machine,← Int.natCast_mul,← Int.natCast_add]
          omega
        · simp only [cons,nil,and_true,Machine]; omega

theorem prefix_ops {v : List Nat} (s : String) (ok : PrefixOK v) :
    Covers (Buf (fun _ _ => False)) (prefixOps s v) := by
  have len := ok.1
  rw [cppPrefix_len] at len
  have perm : (ordered v).Perm v := nearest_perm id _
  have bound (i : Nat) (hi : i<v.length) :
      (cppPrefix v)[i]?.getD 0≤7994001 ∧ (ordered v)[i]?.getD 0≤7994001 := by
    have z := ok.2 i (List.mem_range.mpr (by rw [cppPrefix_len]; omega))
    obtain ⟨x,e,h⟩ := z.2.2
    have total := ok.2 v.length (List.mem_range.mpr (by rw [cppPrefix_len]; omega))
    obtain ⟨t,et,ht⟩ := total.2.2
    have le := perm.length_eq
    rw [cppPrefix,(running_spec _ _).2 _ (by omega),List.take_of_length_le (by omega)] at et
    have lt : i<(ordered v).length := by omega
    have elem {x : Nat} {l : List Nat} (h : x∈l) : x≤l.sum := by
      obtain ⟨p,q,e⟩ := List.append_of_mem h
      rw [e,sum_append,List.sum_cons]; omega
    have hm : (ordered v)[i]≤(ordered v).sum := elem (List.getElem_mem lt)
    simp only [Option.some.injEq,Nat.zero_add] at et
    rw [e,List.getElem?_eq_getElem lt]
    simp only [Option.getD_some]; omega
  unfold prefixOps
  refine cat.mpr ⟨cat.mpr ⟨?_,many ?_⟩,cons.mpr ⟨.test ..,cons.mpr ⟨.drop _,nil⟩⟩⟩
  · refine cons.mpr ⟨.make _ (by omega),cons.mpr ⟨.sort _ (by omega) ?_ perm,
      cons.mpr ⟨.make _ (by decide),nil⟩⟩⟩
    intro x m
    obtain ⟨i,hi,ex⟩ := List.getElem_of_mem (perm.mem_iff.mpr m)
    have h := (bound i (by rw [← perm.length_eq]; exact hi)).2
    rw [List.getElem?_eq_getElem hi,ex,Option.getD_some] at h
    unfold Machine; omega
  · intro i mi
    have hi := List.mem_range.mp mi
    have := bound i hi
    exact cons.mpr ⟨.calc _ (by simp only [cons,nil,and_true,Machine]; omega),
      cons.mpr ⟨.push _ (by omega),nil⟩⟩

#print axioms tests
#print axioms offer_ops
#print axioms prefix_ops
end P2775Temporal.Scan.FinalIntegration.RushRearSafe
