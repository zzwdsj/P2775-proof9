import FinalBillExecution
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World} {x : Ticket}

theorem guarded_price (j : Job T W) (m : x∈tickets j) (r z : Pay)
    (ok : cppAllowed (j.adj.vectors W.holes (ascent T x.2.y 1) x.2.y).sizeG
      (j.adj.otherSize W.holes W.robot x.2.y (x.2.h-1)) (x.2.h-1) r z)
    (fit : (nativeBins j x).fits (payCounts r z)) :
    let v := nativeBins j x
    let price := cppParking v (x.2.h-1) x.2.base r z
    0≤price ∧ price.toNat= (paymentGrid v (x.2.h-1) x.2.base r z x.2.need).price ∧
      (price.toNat:Int)=price := by
  have f := ticket_fork j m
  have p := (ticket_base j m).1
  rw [bins_eq j m] at fit ⊢
  generalize x.2.h=h at f p ok fit ⊢
  cases h with
  | zero => omega
  | succ d =>
    obtain ⟨_,_,_,e,_,_,_⟩ := f.entry j.vs j.ns
    have good := (j.adj.allowed_spec W.holes (e.axis j.vs j.ns j.va j.ha).1 r z).mp ok
    have le := pay_nonnegative j.vs j.ns j.va j.ha f good fit
    intro v price
    have pos : 0≤price := by
      unfold price v
      rw [Nat.add_sub_cancel,park_amount _ _ _ _ _ le]
      omega
    exact ⟨pos,rfl,by omega⟩
#print axioms guarded_price

-- Width is tested before lower(). The actual table address is formed only
-- after the short-circuit tests; neither bound assumes admission to the stream.
theorem offer_address (j : Job T W) (r z : Pay) (need : Bool) (a l : Nat)
    (width : a+l<initWidth T W.robot W.holes) :
    let M := initWidth T W.robot W.holes
    let c := payFront r z
    let tag := 2*c+need.toNat
    CppColumns T.vertices.length ⟨a,l,-(c:Int),need⟩ ∧
    fits32 ((a:Int)+l) ∧ fits32 (-(c:Int)) ∧ fits32 (2*(c:Int)) ∧
    fits32 (tag:Int) ∧ Address M M tag a 0 (l:Int) ∧ (tag*M+a)*M+l<6*M*M := by
  intro M c tag
  have two : 2≤T.vertices.length := by
    have nd : [W.robot,T.root].Nodup := by simp [j.ns]
    exact distinct_length nd (by
      intro y my
      simp only [List.mem_cons,List.not_mem_nil,or_false] at my
      rcases my with rfl|rfl
      · exact j.vs
      exact T.root_mem)
  have cp : c≤2 := by unfold c; cases r <;> cases z <;> decide
  have t : tag<6 := by unfold tag; cases need <;> simp <;> omega
  have k := (capacity_totals j.vs j.va).1
  have hi := j.hi
  have sm : a+l<T.vertices.length := by unfold initWidth at width; omega
  have addr := (init_slots j).2.2.2 tag a l t (by omega) (by omega)
  refine ⟨?_,?_,?_,?_,?_,addr⟩ <;> simp only [CppColumns,right,left,fits32] <;> omega
#print axioms offer_address

theorem first_failed (l : List Nat) (p : Nat → Bool) :
    let k := (l.takeWhile p).length
    k=l.length ∨ ∃ i, l[k]?=some i ∧ p i=false := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    cases h : p x with
    | false => exact Or.inr ⟨x,by simp [List.takeWhile_cons,h],h⟩
    | true => simpa [List.takeWhile_cons,h] using ih
#print axioms first_failed
end P2775Temporal.Scan.Phys
