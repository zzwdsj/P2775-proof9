import UnifiedCppEvents
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys

variable {i n j K H B : Nat} {cs rs : List Layer} {a : ForwardTables} {L raw : Calls}

-- This certificate is indexed by the actual pre-guard prefix, including rejects.
-- Ghost Store.data occurs only in this proof, never in LiveRows.
def ActivePrefix (init : Option Label) (a : ForwardTables) (K H j B : Nat)
    (rs : List Layer) (raw : Calls) : Prop :=
  let accepted := cppSaved B rs raw
  let store := accepted.foldl (storeAdd K H) blank
  ∃ buf, raw.foldl (pushChecked init K H (atGuard a j B)) (some (liveStart init blank.loc))=
      some (LiveRows.mk store.keys store.loc buf) ∧
    Writes init K H accepted store buf ∧ Stored K H store accepted ∧ Models buf store ∧
    (∀ x∈accepted, Address (K+1) (K+H+1) x.1.need.toNat (x.1.a+x.1.l) H x.1.b ∧
      whereId K H x.1<2*(K+1)*(K+H+1) ∧ x.1.b.natAbs≤999) ∧
    liveAdvance K H buf 0 store.loc store.keys=some (switchRow accepted,blank.loc)

theorem CppAt.history (f : CppAt n K H i (cs++rs) L) (u : Located a n (j+1) rs)
    (test : Tested rs raw) (init : Option Label) (B : Nat) :
    ActivePrefix init a K H j B rs raw := by
  have suf (v : Layer → Nat) (l : List Layer) :
      (rs.map v).sum≤((l++rs).map v).sum := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x xs ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  have tk := Nat.le_trans (suf targets cs) f.frame.tasks
  have hh := Nat.le_trans (suf holes cs) f.frame.free
  have valid : ∀ x∈cppSaved B rs raw, KeyRange K H (keyOf x.1) ∧ x.2≤infCost := by
    intro x m
    obtain ⟨⟨t,c⟩,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨tr,fit⟩ := test _ (List.mem_filter.mp mem).1
    obtain ⟨lo,hi,key,_⟩ := where_safe fit tk hh
    rw [cpp_post]
    exact ⟨⟨key,lo,hi⟩,by have := tr.1; dsimp only at this ⊢; unfold infCost; omega⟩
  have range : InRange K H (cppSaved B rs raw) := fun x m => (valid x m).1
  obtain ⟨w,wr,model,em,cl⟩ := drain_ok init range (fun x m => (valid x m).2)
  refine ⟨w,?_,wr,stored_fold range,model,fun x m => where_ok f.hi f.tk f.hh (range x m),?_⟩
  · rw [push_congr init K H raw (h:=cppGuard B rs)
        (fun x m => u.guard B x (f.columns (test x m).2)),live_filter]
    exact live_writes wr
  · rw [live_advance,em,cl]; rfl
#print axioms CppAt.history

theorem CppAt.station_history {r : Layer} (f : CppAt n K H i (r::rs) L)
    (u : Located a n i (r::rs)) (st : Station r) (bit : r.canStop≤1)
    (init : Option Label) (B k : Nat) :
    ActivePrefix init a K H i B rs ((cppStation r rs L).take k) := by
  apply CppAt.history (cs:=[r]) (rs:=rs) f (Located.next (cs:=[r]) (rs:=rs) u)
  exact fun x h => f.station_tested st bit x (List.mem_of_mem_take h)
#print axioms CppAt.station_history

theorem CppAt.chain_history (f : CppAt n K H i (cs++rs) L)
    (u : Located a n i (cs++rs)) (ne : cs≠[]) (pl : ∀ r∈cs, Plain r)
    (init : Option Label) (B k : Nat) :
    ActivePrefix init a K H (i+cs.length-1) B rs ((cppCorridor i n B cs rs L).take k) := by
  have v : Located a n (i+cs.length-1+1) rs := by
    have := f.pos
    rw [show i+cs.length-1+1=i+cs.length by omega]
    exact u.next
  apply f.history v
  intro x hx
  obtain ⟨e,m,y⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hx)
  apply f.chain_tested ne pl
  apply List.mem_flatMap.mpr
  refine ⟨e,m,?_⟩
  rw [← y_at] at y
  rw [← y_all]
  exact (List.takeWhile_sublist _).subset y
#print axioms CppAt.chain_history
end Scan
end P2775Temporal
