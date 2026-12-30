import UnifiedCppStore
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys

variable {n K H i B : Nat} {r : Layer} {cs rs : List Layer} {L M : Calls}

def Tested (rs : List Layer) (raw : Calls) :=
  ∀ x∈raw, Trial rs x.1 x.2 ∧ Fits rs x.1

theorem tested_of_before {raw : Calls} {stream : Prices}
    (e : pricesOf (cppSaved infCost rs raw)=stream) (pre : Phys.Before rs stream)
    (fit : ∀ t c, stream t c → Fits rs t) : Tested rs raw := by
  rintro ⟨t,v⟩ m
  have h : stream t (v+cut t) := by
    rw [← e]
    exact List.mem_map.mpr ⟨(t,v),List.mem_filter.mpr ⟨m,by simp [cppGuard]⟩,cpp_post t v⟩
  obtain ⟨w,eq,a⟩ := pre _ _ h
  have : v=w := by omega
  subst w
  exact ⟨a,fit _ _ h⟩
#print axioms tested_of_before

theorem CppAt.station_tested (a : CppAt n K H i (r::rs) L) (st : Station r)
    (bit : r.canStop≤1) : Tested rs (cppStation r rs L) := by
  refine tested_of_before ?_ (before_station a.frame a.hi a.tk a.hh st bit) ?_
  · rw [(a.station st bit (Nat.le_refl infCost)).1,station_calls]
  · rw [station_stream st.1 bit]; exact fun _ _ m => m.2.1
#print axioms CppAt.station_tested

-- This includes y at the first failed break comparison, without executing later writes.
theorem CppAt.chain_tested (a : CppAt n K H i (cs++rs) L)
    (ne : cs≠[]) (pl : ∀ r∈cs, Plain r) :
    Tested rs (cppCorridor i n infCost cs rs L) := by
  refine tested_of_before ?_ (before_chain a.frame a.hi a.tk a.hh pl ne) ?_
  · rw [(a.chain ne pl (Nat.le_refl infCost)).1,chain_calls]
  · rw [corridor_stream]; exact fun _ _ m => m.2.1
#print axioms CppAt.chain_tested

theorem CppAt.certified (a : CppAt n K H i (cs++rs) L)
    (safe : SafeTable n rs (pricesOf M))
    (fit : ∀ t c, pricesOf M t c → Fits rs t) : Certified n K H M := by
  have suf (f : Layer → Nat) (l : List Layer) :
      (rs.map f).sum≤((l++rs).map f).sum := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x xs ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  exact certify a.hi a.tk a.hh (friend_advance a.hi a.tk a.hh
    (Nat.le_trans (suf targets cs) a.frame.tasks)
    (Nat.le_trans (suf holes cs) a.frame.free) safe fit).1 safe
#print axioms CppAt.certified

theorem CppAt.station_cert (a : CppAt n K H i (r::rs) L) (st : Station r)
    (bit : r.canStop≤1) (bud : B≤infCost) :
    Certified n K H (cppSaved B rs (cppStation r rs L)) := by
  rw [(a.station st bit bud).1]
  apply CppAt.certified (cs:=[r]) (rs:=rs) a
  · rw [station_calls]; exact safe_station a.frame.safe a.frame.env st.1 bit
  · rw [station_calls,station_stream st.1 bit]; exact fun _ _ m => m.2.1
#print axioms CppAt.station_cert

theorem CppAt.chain_cert (a : CppAt n K H i (cs++rs) L)
    (ne : cs≠[]) (pl : ∀ r∈cs, Plain r) (bud : B≤infCost) :
    Certified n K H (cppSaved B rs (cppCorridor i n B cs rs L)) := by
  rw [(a.chain ne pl bud).1]
  apply a.certified
  · rw [chain_calls]; exact safe_chain a.frame.safe a.frame.env pl ne
  · rw [chain_calls,corridor_stream]; exact fun _ _ m => m.2.1
#print axioms CppAt.chain_cert

theorem CppAt.event_address (a : CppAt n K H i (cs++rs) L)
    (e : CppEvent) (m : e∈(cppBatch i n cs L).1) :
    let x := e.1
    Address (cs.length+1) (2*n+1) (x.1.1.need.toNat+x.2.toNat)
      (min x.1.1.a cs.length) n x.1.1.b ∧
    cppSlotInt n cs.length x.1.1 x.2=↑(slot n cs x) ∧ CppRange i n cs x ∧
    0≤e.2 ∧ e.2≤1996002 := by
  have le : cs.length≤n := by have := a.size; rw [List.length_append] at this; omega
  have o := cpp_order_left a.order
  have rg := a.frame.cpp_ranges a.tk a.hh a.hi a.pos o le e m
  have mem : e.1∈requests cs L := by
    rw [(cpp_batch a.pos o a.hi le (a.frame.flow a.tk a.hh)).1] at m
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
    exact h
  exact ⟨(query_address a.frame a.hi a.tk a.hh e.1 mem).1,(cpp_slot_int rg.1.1).1,rg⟩
#print axioms CppAt.event_address
end Scan
end P2775Temporal
