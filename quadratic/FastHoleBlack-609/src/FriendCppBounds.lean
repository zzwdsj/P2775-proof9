import FriendCppGrowth
import FriendMemory
namespace P2775Temporal.Scan.Phys
variable {n K H : Nat} {L : Calls} {rs : List Layer}
def Address (width stride tag key bias : Nat) (b : Int) :=
  let u := (tag*width+key)*stride
  fits32 (tag*width:Int) ∧ fits32 (tag*width+key:Int) ∧ fits32 (u:Int) ∧
    fits32 ((u:Int)+b) ∧ 0≤(u:Int)+b+bias ∧ (u:Int)+b+bias<18000000

theorem address_ok {w s t k h : Nat} {b : Int}
    (width : 0<w ∧ w≤1000) (stride : s≤2000) (tag : t≤5) (key : k<w)
    (bias : h<s) (off : 0≤b+h ∧ b+h<(s:Int)) : Address w s t k h b := by
  have a := Nat.mul_le_mul tag width.2
  have c := Nat.mul_le_mul (show t*w+k≤5999 by omega) stride
  have d := Nat.mul_le_mul (show t*w+k+1≤6000 by omega) stride
  rw [Nat.succ_mul] at d
  unfold Address fits32
  simp only [← Int.natCast_mul,← Int.natCast_add]
  omega
#print axioms address_ok

theorem where_ok {x : EntryState} (hi : n<1000) (tk : K<n) (hh : H<n)
    (key : KeyRange K H (keyOf x)) :
    Address (K+1) (K+H+1) x.need.toNat (x.a+x.l) H x.b ∧
    whereId K H x < 2*(K+1)*(K+H+1) ∧ x.b.natAbs≤999 := by
  simp only [KeyRange,keyOf] at key
  have bit : x.need.toNat<2 := by cases x.need <;> decide
  exact ⟨address_ok (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    addr_bound bit (by omega) (by omega),by omega⟩
#print axioms where_ok

theorem table_price (hi : n<1000) (safe : SafeTable n rs (pricesOf L)) :
    ∀ z∈L, z.2≤50000000 ∧ z.2<infCost := by
  rintro ⟨t,c⟩ m
  have := (safe t c m).2
  have := Nat.mul_le_mul (show 50*n≤50000 by omega) (show n≤1000 by omega)
  simp only [infCost]
  omega
#print axioms table_price

def Certified (n K H : Nat) (M : Calls) :=
  let s := M.foldl (storeAdd K H) blank
  (∀ x∈M, x.2<infCost ∧ x.2≤50000000 ∧
    Address (K+1) (K+H+1) x.1.need.toNat (x.1.a+x.1.l) H x.1.b ∧
    whereId K H x.1<2*(K+1)*(K+H+1) ∧ x.1.b.natAbs≤999) ∧
  s.keys.length≤4*(n*n) ∧ (switchRow M).length≤36*(n*n) ∧
  ∀ init, ∃ w, Writes init K H M s w ∧ Models w s ∧
    emit w 0 s.keys=some (switchRow M) ∧ clearLoc K H s.loc s.keys=blank.loc

theorem certify (hi : n<1000) (tk : K<n) (hh : H<n) (st : friendStore n K H L)
    (safe : SafeTable n rs (pricesOf L)) : Certified n K H L := by
  have p := table_price hi safe
  exact ⟨fun x m => ⟨(p x m).2,(p x m).1,where_ok hi tk hh (st.1 x m)⟩,
    st.2.2.1,st.2.2.2.2.2,fun init => drain_ok init st.1 (fun z m => Nat.le_of_lt (p z m).2)⟩
#print axioms certify
end P2775Temporal.Scan.Phys
