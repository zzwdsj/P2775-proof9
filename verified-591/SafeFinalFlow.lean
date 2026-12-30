import SafeFinalGrid
import SafeFinalStation
import SafeFinalCorridor
namespace P2775Temporal.Scan.Phys

variable {n K H i j B : Nat} {a : ForwardTables} {rs cs : List Layer} {L raw : Calls}

def Guarded (a : ForwardTables) (j : Nat) (rs : List Layer) (raw : Calls) :=
  ∀ x ∈ raw, Trial rs x.1 x.2 ∧
    (∀ c ∈ operands j x.1, LBCell.valid a c) ∧
    ((operands j x.1).map (LBCell.get a)).sum=lower rs x.1 ∧
    Machine x.1.b ∧ Machine (-x.1.b) ∧ Machine (x.1.b.natAbs:Int) ∧
    Machine ((x.2:Int)+(x.1.a+x.1.l:Nat))

theorem guarded (f : CppAt n K H i (cs++rs) L) (u : Located a n (j+1) rs)
    (test : Tested rs raw) : Guarded a j rs raw := by
  intro x m
  obtain ⟨t,h⟩ := test x m
  obtain ⟨v,e⟩ := u.operands_ok (f.columns h)
  refine ⟨t,v,e,?_⟩
  simp only [Trial,cut,right,left] at t
  unfold Machine; omega
#print axioms guarded

def Written (n K H : Nat) (xs : Calls) :=
  let s := xs.foldl (storeAdd K H) blank
  Certified n K H xs ∧ s.keys.length ≤ 4000000 ∧ (switchRow xs).length ≤ 36000000 ∧
    ∃ b c, Writes none K H xs s b ∧ Writes (some (0,0)) K H xs s c ∧
      (∀ i, Defined (c i).v) ∧ emit b 0 s.keys=emit c 0 s.keys ∧
      emit c 0 s.keys=some (switchRow xs) ∧ clearLoc K H s.loc s.keys=blank.loc

theorem written (hi : n<1000) (cert : Certified n K H L) : Written n K H L := by
  have sq := Nat.mul_le_mul (Nat.le_of_lt hi) (Nat.le_of_lt hi)
  exact ⟨cert,Nat.le_trans cert.2.1 (by omega),Nat.le_trans cert.2.2.1 (by omega),same_output cert⟩
#print axioms written

def CacheSafe (n i : Nat) (cs : List Layer) (e : CppEvent) :=
  let x := e.1
  let t := x.1.1
  CppRange i n cs x ∧ Address (cs.length+1) (2*n+1) (t.need.toNat+x.2.toNat)
    (min t.a cs.length) n t.b ∧
  Index (cppSlotInt n cs.length t x.2) (3*(cs.length+1)*(2*n+1)) ∧
  (∀ k, k<cs.length → friendScan ((cppSteps i cs t x.2).take k) t.b 0=
    ((sweep x.2 t (cs.take k)).1.b,↑(bWalk x.2 t (cs.take (k+1))))) ∧
  ∀ y : Nat, y≤cs.length →
    let z := min (t.a:Int) ((cs.length:Int)-1)
    let p := (x.1.2:Int)+x.2.toNat*((cppFirst i cs:Int)-1)+t.l*((cs.length:Int)-1)+z*t.a
    let q := p-z*(z+1)/2
    fits32 (z*(z+1)) ∧ fits32 ((y:Int)*(y-1)) ∧ fits32 p ∧ fits32 q ∧
      fits32 (q+e.2) ∧ fits32 (q+e.2+(y:Int)*(y-1)/2)

theorem cache_safe_event (f : CppAt n K H i (cs++rs) L) (ne : cs≠[])
    (e : CppEvent) (mem : e∈(cppBatch i n cs L).1) : CacheSafe n i cs e := by
  obtain ⟨range,_,p,q⟩ := batch_safe f ne e mem
  obtain ⟨_,lo,up⟩ := cpp_slot_int range.1
  have := f.hi
  have len := f.size
  rw [List.length_append] at len
  have := Nat.mul_le_mul (show 3*(cs.length+1) ≤ 3000 by omega) (show 2*n+1 ≤ 1999 by omega)
  exact ⟨range,(f.event_address e mem).1,⟨lo,up,by omega⟩,p,q⟩
#print axioms cache_safe_event
end P2775Temporal.Scan.Phys
