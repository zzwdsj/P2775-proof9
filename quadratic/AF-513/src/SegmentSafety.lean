import PriceSafety
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

theorem Walk.segment (w : Walk t cs u n) (hy : y≤cs.length)
    : Segment (lockMore t z) cs (lockMore u (z+y)) (n+cs.length*z+tri y) := by
  induction w generalizing y z with
  | @nil t =>
    have e : y=0 := by simpa using hy
    simpa [e,tri] using Segment.nil (t:=lockMore t z)
  | @cons r t d cs u n plain debit real w ih =>
    simp only [List.length_cons] at hy
    let v := y-cs.length
    have bit : v≤1 := by unfold v; omega
    have small : y-v≤cs.length := by unfold v; omega
    have eq : z+v+(y-v)=z+y := by unfold v; omega
    have next := ih (z:=z+v) small
    rw [eq] at next
    obtain ⟨legal,fee⟩ := walk_legal (t:=lockMore t z) plain debit real bit
    rw [← walk_lock] at next
    have run := Segment.cons legal next
    rw [fee,walk_lock,(lock_add _ _ 0).2] at run
    have price : (z+v)+cs.length*(z+v)+tri (y-v)=(cs.length+1)*z+tri y := by
      rw [Nat.succ_mul,Nat.mul_add]
      by_cases l : y≤cs.length
      · rw [show v=0 by unfold v; omega,Nat.mul_zero,Nat.sub_zero]; omega
      · rw [show v=1 by unfold v; omega,show y=cs.length+1 by omega,Nat.mul_one,
            Nat.add_sub_cancel,tri]; omega
    simp only [List.length_cons]
    exact (show _ from by
      rw [show d*(r.idx-1)+cut (walkNext r t d)+n+(cs.length+1)*z+tri y =
        d*(r.idx-1)+(cut (walkNext r t d)+(z+v))+(n+cs.length*(z+v)+tri (y-v)) by omega]
      exact run)
#print axioms Walk.segment

theorem Batch.segment (h : Batch t cs u d) (plain : ∀ r∈cs, Plain r) (ne : cs≠[]) :
    Segment t cs u d := by
  obtain ⟨f,y,hy,rfl,rfl⟩ := h
  rw [save_once f t plain ne]
  simpa [lockMore] using (sweep_walk f t plain).segment (z:=0) hy
#print axioms Batch.segment

theorem Segment.exit_cut (q : Segment t rs u d) : cut u≤cut t+5*mass rs := by
  induction q with
  | nil => omega
  | @cons r rs t u p d g _ ih =>
    have := cut_step g
    have := show 1≤units r by unfold units; omega
    rw [show mass (r::rs)=units r+mass rs by simp [mass]]
    omega
#print axioms Segment.exit_cut

def SafePrice (n : Nat) (rs : List Layer) (t : EntryState) (c : Nat) :=
  cut t+5*mass rs≤7*n ∧ c+12*mass rs*n≤50*n*n

def SafeList (n : Nat) (rs : List Layer) :=
  ∀ r∈rs, r.idx≤n ∧ ∀ x∈r.side, x≤n

theorem SafePrice.advance {c : Nat} (h : SafePrice n (cs++rs) t c)
    (env : SafeList n (cs++rs)) (q : Segment t cs u d) : SafePrice n rs u (c+d) := by
  have eq : mass (cs++rs)=mass cs+mass rs := by
    suffices ∀ l, mass (l++rs)=mass l+mass rs from this cs
    intro l
    induction l with
    | nil => simp [mass]
    | cons r l ih => simp only [mass,List.cons_append,List.map_cons,List.sum_cons] at *; omega
  unfold SafePrice at h ⊢
  rw [eq,Nat.mul_add 12,Nat.add_mul] at h
  have := q.exit_cut
  have := (q.price (fun r m => env _ (List.mem_append_left _ m)) (by omega)).2
  exact ⟨by omega,by omega⟩
#print axioms SafePrice.advance

def SafeTable (n : Nat) (rs : List Layer) (I : Prices) :=
  ∀ t c, I t c → SafePrice n rs t c

theorem SafeTable.bound {I : Prices} {L : Table} (ok : SafeTable n rs I)
    (hi : n<1000) (en : Enumerates I L) : Bounded L := by
  intro k b h x m
  have := (ok _ _ ((en k b h x).mp m).2).2
  have := (int_margin n hi).1
  rw [show 100*n*n=2*(50*n*n) by simp [← Nat.mul_assoc]] at this
  omega
#print axioms SafeTable.bound

theorem pack_sub {I : Prices} {L : Table} (en : Enumerates I L) (bound : Bounded L)
    (h : packed L t d) : I t d := by
  let k := t.a+t.l
  have valid (x) (m : x∈L k t.b t.need) :=
    And.intro ((en _ _ _ x).mp m).1 (bound _ _ _ _ m)
  have e := ((en _ _ _ _).mp ((compress_spec valid).2.1 h)).2
  simpa [labelState,k,show t.a+t.l-t.a=t.l by omega] using e
#print axioms pack_sub

end Scan
end P2775Temporal
