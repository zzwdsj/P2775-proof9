import OfferFees
import RunCost
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

variable {A : Holes} {B : Nat} {skip : EntryState → Nat → Prop}

theorem safe_rows (vs : T.valid s) (A : Holes) : SafeList T.vertices.length (rows T s A) := by
  intro r m
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
  have := (List.mem_range'_1.mp mi).2
  have := depth_size vs
  refine ⟨show i≤_ by omega,?_⟩
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact dist_size _ _ _
#print axioms safe_rows

theorem safe_start (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A)
    (ha : A s=true) :
    SafeTable T.vertices.length (rows T s A) (cheapest (entriesFor T s A B skip)) := by
  intro t c m
  obtain ⟨off,w,_,_,_⟩ := m.1
  obtain ⟨tk,_,small⟩ := capacity_totals vs va
  change mass (rows T s A)<T.vertices.length at small
  have width : t.a+t.l<T.vertices.length := by omega
  have := offer_size off vs ns va ha width
  obtain ⟨_,neg,cl,_⟩ := offer_width off vs ns va ha
  have cap := Nat.mul_le_mul_right T.vertices.length (Nat.le_of_lt small)
  unfold SafePrice cut
  unfold left at cl
  rw [Nat.mul_assoc 12,Nat.mul_assoc 50]
  omega
#print axioms safe_start

theorem safe_station {n : Nat} {I : Prices} {r : Layer} {rs : List Layer}
    (h : SafeTable n (r::rs) I) (env : SafeList n (r::rs))
    (inner : r.terminal=false) (bit : r.canStop≤1) :
    SafeTable n rs (stationStream I B r rs) := by
  rw [station_stream inner bit]
  rintro _ _ ⟨⟨t,c,p,m,g,rfl,rfl⟩,_⟩
  have seg := Segment.cons g (Segment.nil (t:=out r t p))
  have := (h _ _ m).advance (cs:=[r]) (rs:=rs) env seg
  simpa [Nat.add_assoc] using this
#print axioms safe_station

theorem safe_chain {n : Nat} {I : Prices} {cs rs : List Layer}
    (h : SafeTable n (cs++rs) I) (env : SafeList n (cs++rs))
    (plain : ∀ r∈cs, Plain r) (ne : cs≠[]) :
    SafeTable n rs (corridorStream I B cs rs) := by
  rw [corridor_stream]
  rintro _ _ ⟨⟨t,c,d,m,g,rfl⟩,_⟩
  exact (h _ _ m).advance env (g.segment plain ne)
#print axioms safe_chain

theorem safe_pack {n : Nat} {I : Prices} {L : Table} {rs : List Layer}
    (h : SafeTable n rs I) (hi : n<1000) (en : Enumerates I L) :
    Bounded L ∧ SafeTable n rs (packed L) :=
  ⟨h.bound hi en,fun _ _ m => h _ _ (pack_sub en (h.bound hi en) m)⟩
#print axioms safe_pack
end Scan
end P2775Temporal
