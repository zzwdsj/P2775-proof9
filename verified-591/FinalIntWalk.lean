import FinalBillTotal
import CorridorCppPrefix
namespace P2775Temporal.Scan.Phys
variable {n i K H : Nat} {cs rs : List Layer} {L : Calls}

theorem walk_products {a l r y first g v w : Int}
    (ha : 0≤a ∧ a≤999) (hl : 0≤l ∧ l≤999) (hr : 1≤r ∧ r≤999)
    (hy : 0≤y ∧ y≤r) (hf : 1≤first ∧ first≤1998) (hg : 0≤g ∧ g≤1)
    (hv : 0≤v ∧ v≤50000000) (hw : 0≤w ∧ w≤1996002) :
    let z := min a (r-1)
    let p := v+g*(first-1)+l*(r-1)+z*a
    let q := p-z*(z+1)/2
    fits32 (g*(first-1)) ∧ fits32 (l*(r-1)) ∧ fits32 (z*a) ∧
    fits32 (z*(z+1)) ∧ fits32 (y*(y-1)) ∧ fits32 (v+g*(first-1)) ∧
    fits32 (v+g*(first-1)+l*(r-1)) ∧ fits32 p ∧ fits32 q ∧ fits32 (q+w) ∧
    fits32 (q+w+y*(y-1)/2) ∧ q+w+y*(y-1)/2<1000000000 := by
  intro z p q
  have hz : 0≤z ∧ z≤999 := by unfold z; omega
  have := friend_mul hl.1 hl.2 (y:=r-1) (by omega) (by omega)
  have := friend_mul hz.1 hz.2 (y:=a) (by omega) (by omega)
  have := friend_mul hz.1 hz.2 (y:=z+1) (by omega) (by omega)
  have := friend_mul hy.1 (by omega) (y:=y-1) (by omega) (by omega)
  have t : 0≤g*(first-1) ∧ g*(first-1)≤1997 := by
    have e : g=0 ∨ g=1 := by omega
    rcases e with e|e <;> rw [e] <;> simp <;> omega
  unfold q p fits32
  omega
#print axioms walk_products

theorem batch_safe (a : CppAt n K H i (cs++rs) L) (ne : cs≠[])
    (e : CppEvent) (mem : e∈(cppBatch i n cs L).1) :
    let x := e.1
    let t := x.1.1
    CppRange i n cs x ∧ fits32 (cppSlotInt n cs.length t x.2) ∧
    (∀ k, k<cs.length → friendScan ((cppSteps i cs t x.2).take k) t.b 0=
      ((sweep x.2 t (cs.take k)).1.b,↑(bWalk x.2 t (cs.take (k+1))))) ∧
    ∀ y : Nat, y≤cs.length →
      let z := min (t.a:Int) ((cs.length:Int)-1)
      let p := (x.1.2:Int)+x.2.toNat*((cppFirst i cs:Int)-1)+t.l*((cs.length:Int)-1)+z*t.a
      let q := p-z*(z+1)/2
      fits32 (z*(z+1)) ∧ fits32 ((y:Int)*(y-1)) ∧ fits32 p ∧ fits32 q ∧
        fits32 (q+e.2) ∧ fits32 (q+e.2+(y:Int)*(y-1)/2) := by
  have o := cpp_order_left a.order
  have hi := a.hi
  have len := a.size
  rw [List.length_append] at len
  have le : cs.length≤n := by omega
  have pos := a.pos
  have ib : i≤n := by
    cases cs with
    | nil => contradiction
    | cons r l =>
      have h := (a.frame.env r (.head _)).1
      have := (consecutive_cons.mp o).1
      omega
  obtain ⟨range,lo,up⟩ := a.frame.cpp_ranges a.tk a.hh hi pos o le e mem
  have slotEq := cpp_slot_int range.1
  have lim := (cells (show 0<n by omega) a.tk a.hh (m:=0) (by omega) le).2.2.1
  have sq := Nat.mul_le_mul (show n≤999 by omega) (show n≤999 by omega)
  have slotSafe : fits32 (cppSlotInt n cs.length e.1.1.1 e.1.2) := by unfold fits32; omega
  refine ⟨range,slotSafe,fun _ h => cpp_prefix_qw pos o range.1.2 h,?_⟩
  rw [(cpp_batch pos o hi le (a.frame.flow a.tk a.hh)).1] at mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  obtain ⟨z,mz,u⟩ := List.mem_flatMap.mp hx
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp u
  have key := a.frame.keys z mz
  simp only [KeyRange,keyOf] at key
  have := a.tk
  have price := (table_price hi a.frame.safe z mz).1
  have first := cpp_first o
  have bit : f.toNat≤1 := by cases f <;> decide
  have := List.length_pos_iff.mpr ne
  intro y hy
  have h := walk_products (a:=z.1.a) (l:=z.1.l) (r:=cs.length) (y:=y)
    (first:=cppFirst i cs) (g:=f.toNat) (v:=z.2) (w:=(recompute cs (z,f):Int))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ⟨lo,up⟩
  exact ⟨h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.1⟩
#print axioms batch_safe
end P2775Temporal.Scan.Phys
