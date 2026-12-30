import EarlyUse
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

def Consecutive (i : Nat) (rs : List Layer) := rs.map Layer.idx=List.range' i rs.length

theorem consecutive_cons : Consecutive i (r::rs) ↔ r.idx=i ∧ Consecutive (i+1) rs := by
  simp [Consecutive,List.range'_succ]
#print axioms consecutive_cons

def prepaid (t : EntryState) : EntryState := ⟨t.a,t.l,t.b-1,false⟩

theorem prepaid_cut (t : EntryState) : cut (prepaid t)≤cut t+1 := by
  simp only [cut,prepaid]
  omega
#print axioms prepaid_cut

def cancelGive (r : Layer) (p : Pick) : Pick := {p with give:=0,m:=p.m+ds r p}

theorem Legal.cancel (g : Legal r t p) (one : p.give=1) (later : 1<r.idx) :
    Legal r (prepaid t) (cancelGive r p) ∧ out r (prepaid t) (cancelGive r p)=out r t p ∧
    localFee r (cancelGive r p)+(r.idx-1)≤localFee r p := by
  have ds0 : ds r (cancelGive r p)=0 := by simp [ds,dc,cancelGive]
  refine ⟨⟨Nat.zero_le _,by rw [ds0,Nat.add_zero]; exact g.capacity,g.parking,g.bit,g.last,
      g.available,g.use,g.release⟩,?_,?_⟩
  · cases re : r.realHole <;> simp [out,own,cancelGive,prepaid,dc,ds,re,one,show r.idx≠1 by omega]
      <;> omega
  · unfold localFee
    rw [ds0]
    simp only [cancelGive,Nat.add_zero,Nat.zero_mul,one]
    repeat' first | omega | split
#print axioms Legal.cancel

theorem Run.prepay (run : Run t rs n) (need : t.need=true) (later : 1<i)
    (order : Consecutive i rs) : ∃ m, Run (prepaid t) rs m ∧ m+(i-1)≤n := by
  induction run generalizing i with
  | nil d => have no := d.2.2.2; rw [need] at no; contradiction
  | @cons t r p rs n g tail ih =>
    obtain ⟨eq,h⟩ := consecutive_cons.mp order
    have lim := g.debit
    rw [need] at lim
    simp only [Bool.toNat_true] at lim
    by_cases z : p.give=0
    · have legal : Legal r (prepaid t) p := ⟨by simp [z],g.capacity,g.parking,g.bit,g.last,
        g.available,g.use,g.release⟩
      have outEq : out r (prepaid t) p=prepaid (out r t p) := by
        simp [prepaid,out,own,show r.idx≠1 by omega]
        <;> omega
      have n' : (out r t p).need=true := by simp [out,need,z]
      obtain ⟨m,rn,le⟩ := ih n' (by omega) h
      rw [← outEq] at rn
      refine ⟨_,.cons legal rn,?_⟩
      rw [outEq]
      have := prepaid_cut (out r t p)
      omega
    · obtain ⟨l,e,fee⟩ := g.cancel (by omega) (by omega)
      rw [← e] at tail
      refine ⟨_,.cons l tail,?_⟩
      rw [e]; omega
#print axioms Run.prepay

end Scan
end P2775Temporal
