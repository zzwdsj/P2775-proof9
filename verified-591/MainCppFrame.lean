import MainCppAdaptive
import CorridorCppEmit
import ForwardExec
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {i n K H B : Nat} {cs rs : List Layer} {L : Calls} {r : Layer}

theorem cpp_order_left (o : Consecutive i (cs++rs)) : Consecutive i cs := by
  induction cs generalizing i with
  | nil => simp [Consecutive]
  | cons r cs ih =>
    obtain ⟨e,t⟩ := consecutive_cons.mp o
    exact consecutive_cons.mpr ⟨e,ih t⟩
#print axioms cpp_order_left

structure CppAt (n K H i : Nat) (rs : List Layer) (L : Calls) : Prop where
  frame : FrameOK n K H rs L
  order : Consecutive i rs
  sorted : CppSorted rs
  pos : 0<i
  size : rs.length≤n
  hi : n<1000
  tk : K<n
  hh : H<n

theorem CppAt.reduce (a : CppAt n K H i rs L) (C : Nat) :
    CppAt n K H i rs (reduceCalls L rs C) :=
  { a with frame:=a.frame.reduce C }
#print axioms CppAt.reduce

theorem CppAt.station (a : CppAt n K H i (r::rs) L) (st : Station r)
    (bit : r.canStop≤1) (bud : B≤infCost) :
    cppSaved B rs (cppStation r rs L)=stationCalls L B r rs ∧
    CppAt n K H (i+1) rs (switchRow (stationCalls L B r rs)) := by
  have s := station_calls L B r rs
  have safe := safe_station (B:=B) a.frame.safe a.frame.env st.1 bit
  rw [← s] at safe
  rw [station_stream st.1 bit] at s
  have next := (FrameOK.next (cs:=[r]) (rs:=rs) a.frame a.hi safe
    (by intro t c m; rw [s] at m; exact m.2.1)).2
  exact ⟨cpp_station st.1 bit (a.sorted r (.head _)) L bud,next,
    (consecutive_cons.mp a.order).2,fun _ m => a.sorted _ (.tail _ m),Nat.succ_pos _,
    Nat.le_trans (Nat.le_succ _) a.size,a.hi,a.tk,a.hh⟩
#print axioms CppAt.station

theorem CppAt.chain (a : CppAt n K H i (cs++rs) L) (ne : cs≠[])
    (pl : ∀ r∈cs, Plain r) (bud : B≤infCost) :
    cppSaved B rs (cppCorridor i n B cs rs L)=chainCalls L B cs rs ∧
    CppAt n K H (i+cs.length) rs (switchRow (chainCalls L B cs rs)) ∧
    ∀ e∈(cppBatch i n cs L).1, CppRange i n cs e.1 ∧ 0≤e.2 ∧ e.2≤1996002 := by
  have s := chain_calls L B cs rs
  have safe := safe_chain (B:=B) a.frame.safe a.frame.env pl ne
  rw [← s] at safe
  rw [corridor_stream] at s
  have next := (a.frame.next a.hi safe (by intro t c m; rw [s] at m; exact m.2.1)).2
  have size := a.size
  rw [List.length_append] at size
  have pos := a.pos
  have o := cpp_order_left a.order
  exact ⟨cpp_corridor pos o a.hi (by omega) (a.frame.flow a.tk a.hh) pl ne bud,
    ⟨next,suffix_order a.order,fun _ m => a.sorted _ (List.mem_append_right _ m),by omega,
      by omega,a.hi,a.tk,a.hh⟩,
    a.frame.cpp_ranges a.tk a.hh a.hi pos o (by omega)⟩
#print axioms CppAt.chain

variable {T : RootedTree} {W : World}

theorem Job.cpp_at (j : Job T W) (B : Nat) :
    let n := T.vertices.length
    let rs := rows T W.robot W.holes
    CppAt n (rs.map targets).sum (rs.map holes).sum 1 rs (j.adj.start W.robot W.holes B) := by
  obtain ⟨tk,hh,_⟩ := capacity_totals j.vs j.va
  refine ⟨j.first_frame B,rows_order _ _ _,?_,by decide,?_,j.hi,tk,hh⟩
  · intro r m
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    exact (side_sorted j.vs j.va u).1
  · simpa [rows] using depth_size j.vs
#print axioms Job.cpp_at
end Scan
end P2775Temporal
