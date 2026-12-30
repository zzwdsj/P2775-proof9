import RowSemantics
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

def offset (t : EntryState) : EntryState := ⟨t.a-1,t.l,t.b+1,t.need⟩

theorem offset_cut (pos : 0<t.a) : cut (offset t) ≤ cut t := by
  simp only [offset,cut]
  omega
#print axioms offset_cut

theorem Run.offset_run (h : Run t rs n) (pos : 0<t.a) :
    ∃ m, Run (offset t) rs m ∧ m≤n := by
  induction h with
  | nil d => have := d.1; omega
  | @cons t r p rs n g tail ih =>
    have av := g.available
    by_cases lt : p.x<t.a
    · have legal : Legal r (offset t) p :=
        ⟨g.debit,g.capacity,g.parking,g.bit,g.last,by simp only [offset]; omega,g.use,g.release⟩
      have pa : 0<(out r t p).a := by simp only [out]; omega
      have eq : out r (offset t) p=offset (out r t p) := by
        simp [out,offset,own]
        <;> omega
      obtain ⟨m,q,le⟩ := ih pa
      rw [← eq] at q
      refine ⟨_,.cons legal q,?_⟩
      rw [eq]
      have := offset_cut pa
      omega
    · let q := {p with x:=p.x-1}
      have use := g.use
      have legal : Legal r (offset t) q :=
        ⟨g.debit,g.capacity,g.parking,g.bit,g.last,by simp only [offset,q]; omega,
          by simp only [q]; omega,g.release⟩
      have eq : out r (offset t) q=out r t p := by
        simp [out,q,offset,own,dc]
        <;> omega
      have fee : localFee r q≤localFee r p := by
        have e : ds r q=ds r p := rfl
        unfold localFee
        rw [e]
        simp only [q]
        repeat' first | omega | split
      rw [← eq] at tail
      refine ⟨_,.cons legal tail,?_⟩
      rw [eq]; omega
#print axioms Run.offset_run

def early (t : EntryState) := min t.a 1

theorem Run.early_use (h : Run t (r::rs) n) (no : r.canStop=0) :
    ∃ p m, Legal r t p ∧ p.x=early t ∧ Run (out r t p) rs m ∧
      localFee r p+cut (out r t p)+m≤n := by
  cases h with
  | @cons _ _ p _ k g tail =>
    have av := g.available
    have use := g.use
    have s : p.stop=0 := by have := g.parking; omega
    by_cases e : p.x=early t
    · exact ⟨_,_,g,e,tail,Nat.le_refl _⟩
    unfold early at e
    have z : p.x=0 := by omega
    have pos : 0<(out r t p).a := by simp [out,s,z]; omega
    let q := {p with x:=1}
    have l : Legal r t q :=
      ⟨g.debit,g.capacity,g.parking,g.bit,g.last,by simp only [q]; omega,
        by simp [q],g.release⟩
    have eq : out r t q=offset (out r t p) := by
      simp [out,q,offset,own,dc,s,z]
    have f : localFee r q=localFee r p := by simp [localFee,q,ds,dc,s]
    obtain ⟨m,h,le⟩ := tail.offset_run pos
    refine ⟨q,m,l,by simp only [q,early]; omega,by rw [eq]; exact h,?_⟩
    rw [eq,f]
    have := offset_cut pos
    omega
#print axioms Run.early_use

end Scan
end P2775Temporal
