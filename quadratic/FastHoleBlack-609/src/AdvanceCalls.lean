import GroupCalls
namespace P2775Temporal
namespace Scan
def rowOut (L : Calls) (q : RowKey) : Calls :=
  let (k,b,h) := q
  (compress infCost k (grouped L k b h)).map fun x => (labelState k b h x,x.2)

def switchRow (L : Calls) := ((liveKeys L.reverse).reverse).flatMap (rowOut L)

theorem row_valid {L : Calls} (bd : Bounded (grouped L)) (k b h) :
    ∀ x∈grouped L k b h, x.1≤k ∧ x.2≤infCost :=
  fun x m => ⟨((grouped_enum L k b h x).mp m).1,bd _ _ _ _ m⟩
#print axioms row_valid

theorem switch_spec {L : Calls} (bd : Bounded (grouped L)) :
    pricesOf (switchRow L)=packed (grouped L) := by
  funext t c
  apply propext
  simp only [pricesOf,switchRow,List.mem_flatMap,List.mem_reverse]
  constructor
  · rintro ⟨⟨k,b,h⟩,_,m⟩
    obtain ⟨x,mx,e⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have valid := row_valid bd k b h
    have le := (valid x ((compress_spec valid).2.1 mx)).1
    simpa [packed,labelState,Nat.add_sub_of_le le] using mx
  · intro m
    have valid := row_valid bd (t.a+t.l) t.b t.need
    have orig := (compress_spec valid).2.1 m
    have ht := ((grouped_enum L _ _ _ _).mp orig).2
    have e : labelState (t.a+t.l) t.b t.need (t.a,c)=t := by
      simp [labelState,Nat.add_sub_cancel_left]
    rw [e] at ht
    refine ⟨keyOf t,(live_keys _).2 _ |>.mpr ⟨t,c,List.mem_reverse.mpr ht,rfl⟩,?_⟩
    exact List.mem_map.mpr ⟨(t.a,c),m,Prod.ext e rfl⟩
#print axioms switch_spec

theorem switch_size {L : Calls} {n : Nat} (bd : Bounded (grouped L))
    (cap : (liveKeys L.reverse).length≤4*(n*n)) : (switchRow L).length≤36*(n*n) := by
  rw [switchRow,List.flatMap_def]
  apply labels_size
  · simpa
  intro l m
  obtain ⟨⟨k,b,h⟩,_,rfl⟩ := List.mem_map.mp m
  simpa [rowOut] using (compress_spec (row_valid bd k b h)).1
#print axioms switch_size
end Scan
end P2775Temporal
