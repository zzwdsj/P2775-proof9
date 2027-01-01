import StoreAdvance
import CachedCalls
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

abbrev Locations := Nat → Option Nat
def drain (K H : Nat) (loc : Locations) (L : Calls) : Calls × Locations :=
  let S := L.foldl (storeAdd K H) {blank with loc:=loc}
  (emitRows K H S,clearLoc K H S.loc S.keys)

structure FrameOK (n K H : Nat) (rs : List Layer) (L : Calls) : Prop where
  keys : InRange K H L
  safe : SafeTable n rs (pricesOf L)
  env : SafeList n rs
  tasks : (rs.map targets).sum≤K
  free : (rs.map holes).sum≤H

variable {K H n B : Nat} {rs cs : List Layer} {L M : Calls}

theorem drain_spec (h : InRange K H L) :
    drain K H blank.loc L=(switchRow L,blank.loc) :=
  Prod.ext (emit_spec (stored_fold h)) (clear_all (stored_fold h).1)
#print axioms drain_spec

theorem FrameOK.flow (h : FrameOK n K H rs L) (tk : K<n) (hh : H<n) :
    FlowBound n L := by
  intro x m
  have a := h.keys x m
  simp only [KeyRange,keyOf] at a
  omega
#print axioms FrameOK.flow

theorem FrameOK.reduce (h : FrameOK n K H rs L) (B : Nat) :
    FrameOK n K H rs (reduceCalls L rs B) :=
  ⟨fun _ m => h.keys _ (List.mem_filter.mp m).1,
   fun _ _ m => h.safe _ _ (List.mem_filter.mp m).1,h.env,h.tasks,h.free⟩
#print axioms FrameOK.reduce

theorem FrameOK.next (h : FrameOK n K H (cs++rs) L) (hi : n<1000)
    (safe : SafeTable n rs (pricesOf M))
    (fit : ∀ t c, pricesOf M t c → Fits rs t) :
    drain K H blank.loc M=(switchRow M,blank.loc) ∧ FrameOK n K H rs (switchRow M) := by
  have tk := h.tasks
  have hh := h.free
  have suf (f : Layer → Nat) : (rs.map f).sum≤((cs++rs).map f).sum := by
    clear tk hh safe fit h
    induction cs with
    | nil => exact Nat.le_refl _
    | cons x xs ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  have tk := Nat.le_trans (suf targets) tk
  have hh := Nat.le_trans (suf holes) hh
  have range : InRange K H M := by
    rintro ⟨t,c⟩ m
    obtain ⟨a,b,d,_⟩ := where_safe (fit t c m) (k:=K) (n:=H) (by omega) (by omega)
    exact ⟨d,a,b⟩
  obtain ⟨bd,q⟩ := safe_pack safe hi (grouped_enum M)
  rw [← switch_spec bd] at q
  refine ⟨drain_spec range,?_,q,fun _ m => h.env _ (List.mem_append_right _ m),by omega,by omega⟩
  rintro ⟨t,c⟩ m
  change pricesOf (switchRow M) t c at m
  rw [switch_spec bd] at m
  exact range (t,c) (pack_sub (grouped_enum M) bd m)
#print axioms FrameOK.next

variable {T : RootedTree} {W : World}
theorem Job.first_frame (j : Job T W) (B : Nat) :
    let rs := rows T W.robot W.holes
    FrameOK T.vertices.length (rs.map targets).sum (rs.map holes).sum rs
      (j.adj.start W.robot W.holes B) := by
  intro rs
  have start := j.adj.start_spec j.vs j.ns j.va j.ha j.hi B
  refine ⟨?_,by rw [start]; exact safe_start j.vs j.ns j.va j.ha,
    safe_rows j.vs _,Nat.le_refl _,Nat.le_refl _⟩
  rintro ⟨t,c⟩ m
  change pricesOf (j.adj.start W.robot W.holes B) t c at m
  rw [start] at m
  obtain ⟨off,w,hole,_⟩ := m.1
  have neg := (offer_width off j.vs j.ns j.va j.ha).2.1
  unfold left at hole
  simp only [KeyRange,keyOf,rs]
  omega
#print axioms Job.first_frame
end Scan
end P2775Temporal
