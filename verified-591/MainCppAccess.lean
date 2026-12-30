import MainCppProgram
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {i n K H B : Nat} {cs rs : List Layer} {L : Calls} {r : Layer}

-- takeWhile stops before a terminal or a nonempty side, even if it has no holes.
def cppSpan (xs : List Layer) :=
  xs.takeWhile fun r => !r.terminal && decide (r.canStop=0)

theorem cpp_span (pl : ∀ r∈cs, Plain r) (edge : Boundary rs) :
    cppSpan (cs++rs)=cs ∧ rs≠[] := by
  have stop : cppSpan rs=[] ∧ rs≠[] := by
    rcases edge with ⟨z,tail,rfl,st⟩|⟨z,rfl,last⟩
    · simp [cppSpan,show z.canStop≠0 by have := st.2; omega]
    · simp [cppSpan,last]
  refine ⟨?_,stop.2⟩
  induction cs with
  | nil => exact stop.1
  | cons z xs ih =>
    have a := pl z (.head _)
    have rest := ih (fun _ m => pl _ (.tail _ m))
    unfold cppSpan at rest ⊢
    simp [a.1,a.2.2,rest]
#print axioms cpp_span

def CppColumns (n : Nat) (t : EntryState) := right t≤n ∧ left t≤n

theorem CppAt.columns (a : CppAt n K H i (cs++rs) L)
    {t : EntryState} (fit : Fits rs t) : CppColumns n t := by
  have k := a.frame.tasks
  have h := a.frame.free
  have tk := a.tk
  have hh := a.hh
  have add (l s : List Nat) : (l++s).sum=l.sum+s.sum := by
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_assoc]
  simp only [List.map_append,add] at k h
  exact cpp_range_fit fit (by omega) (by omega)
#print axioms CppAt.columns

theorem CppAt.station_columns (a : CppAt n K H i (r::rs) L) (st : Station r)
    (bit : r.canStop≤1) (x : EntryState × Nat) (m : x∈cppStation r rs L) :
    CppColumns n x.1 :=
  CppAt.columns (cs:=[r]) (rs:=rs) a (cpp_station_fits st.1 bit (a.sorted r (.head _)) m)
#print axioms CppAt.station_columns

-- Includes the first y failing the price test. lim<0 or failed supply gives no y.
theorem CppAt.y_columns (a : CppAt n K H i (cs++rs) L) (u : EntryState) (y : Nat)
    (m : y∈yValues u cs.length rs) : CppColumns n (lockMore u y) :=
  a.columns (y_room.mp ((y_values _ _ _ _).mp m)).2
#print axioms CppAt.y_columns

theorem CppAt.best_columns (a : CppAt n K H i (cs++rs) L) (ne : cs≠[])
    (pl : ∀ r∈cs, Plain r) (edge : Boundary rs) (bud : B≤infCost)
    (x : EntryState × Nat)
    (m : x∈switchRow (cppSaved B rs (cppCorridor i n B cs rs L))) :
    CppColumns n x.1 ∧ (x.2:Int)+lower rs x.1-(x.1.a+x.1.l:Nat)-x.1.b.natAbs=↑(cppScore rs x) := by
  rw [(a.chain ne pl bud).1] at m
  have st := chain_calls L B cs rs
  have safe := safe_chain (B:=B) a.frame.safe a.frame.env pl ne
  rw [← st] at safe
  have en := grouped_enum (chainCalls L B cs rs)
  have bd := safe.bound a.hi en
  change pricesOf (switchRow (chainCalls L B cs rs)) x.1 x.2 at m
  rw [switch_spec bd] at m
  have q := pack_sub en bd m
  rw [st,corridor_stream] at q
  exact ⟨a.columns q.2.1,cpp_score_signed (cpp_span pl edge).2 x⟩
#print axioms CppAt.best_columns

-- The two physical LB rows come from the same successful path and side construction.
theorem InputTree.cpp_table (I : InputTree) {s : Nat} (hs : s<I.n) {l : List Nat}
    (hit : pathFrom I.g I.n I.t s=.hit l) (A : Holes) (j : Nat)
    (t : EntryState) (ok : CppColumns I.n t) :
    let D := l.length-1
    tableLower I.n D (cppLayer I.g (listLine l) I.n D A) j t=
      lower (tailLayers (row I.tree s A) D (j+1)) t := by
  intro D
  rw [table_lower _ _ _ (fun _ _ => rfl) _ _ ok.1 ok.2]
  apply congrArg (fun xs => lower xs t)
  apply List.map_congr_left
  intro k m
  have := List.mem_range'_1.mp m
  exact I.layer_at hs hit (show k≤D by omega) A
#print axioms InputTree.cpp_table
end Scan
end P2775Temporal
