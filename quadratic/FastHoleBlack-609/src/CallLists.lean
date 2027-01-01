import StationRange
namespace P2775Temporal
namespace Scan
abbrev Calls := List (EntryState × Nat)
def pricesOf (L : Calls) : Prices := fun t c => (t,c)∈L
def testLimit (B x : Nat) := decide (B=infCost ∨ x≤B)
def stationCalls (L : Calls) (B : Nat) (r : Layer) (rs : List Layer) : Calls :=
  L.flatMap fun (t,c) =>
    ((picks r rs t).filter fun p =>
      testLimit B (c+localFee r p+lower rs (out r t p))).map fun p =>
        (out r t p,c+localFee r p+cut (out r t p))

theorem station_calls (L : Calls) (B : Nat) (r : Layer) (rs : List Layer) :
    pricesOf (stationCalls L B r rs)=stationStream (pricesOf L) B r rs := by
  funext u v
  apply propext
  simp only [pricesOf,stationCalls,List.mem_flatMap,List.mem_map,List.mem_filter,
    testLimit,decide_eq_true_eq,picks_spec,Prod.mk.injEq,stationStream,Under]
  constructor
  · rintro ⟨⟨t,c⟩,m,p,⟨g,h⟩,rfl,rfl⟩
    exact ⟨t,c,p,m,g,rfl,h,rfl⟩
  · rintro ⟨t,c,p,m,g,rfl,h,rfl⟩
    exact ⟨(t,c),m,p,⟨g,h⟩,rfl,rfl⟩
#print axioms station_calls

def yValues (u : EntryState) (r : Nat) (rs : List Layer) :=
  let lim := min (r:Int) (((rs.map targets).sum:Int)-u.a-u.l-max 0 u.b)
  if max 0 (-u.b)+u.need.toNat≤((rs.map holes).sum:Int) then
    List.range (lim+1).toNat else []

theorem y_values (u : EntryState) (r : Nat) (rs : List Layer) (y : Nat) :
    y∈yValues u r rs ↔ yRoom u r rs y := by
  unfold yValues yRoom
  dsimp only
  split
  · rw [List.mem_range]; omega
  · rename_i h; simp [h]
#print axioms y_values

def chainCalls (L : Calls) (B : Nat) (cs rs : List Layer) : Calls :=
  L.flatMap fun (t,c) =>
    (if t.need && cs.any Layer.realHole then [false,true] else [false]).flatMap fun f =>
      let u := (sweep f t cs).1
      ((yValues u cs.length rs).filter fun y =>
        testLimit B (c+preSave f t cs y+lower rs (lockMore u y))).map fun y =>
          (lockMore u y,c+preSave f t cs y+cut (lockMore u y))

theorem modes_list (t : EntryState) (cs : List Layer) (f : Bool) :
    f∈(if t.need && cs.any Layer.realHole then [false,true] else [false]) ↔ Mode f t cs := by
  cases f <;> cases h : t.need <;> cases e : cs.any Layer.realHole <;> simp [Mode,h,e]
#print axioms modes_list

theorem chain_calls (L : Calls) (B : Nat) (cs rs : List Layer) :
    pricesOf (chainCalls L B cs rs)=corridorStream (pricesOf L) B cs rs := by
  funext u v
  apply propext
  simp only [pricesOf,chainCalls,List.mem_flatMap,List.mem_map,List.mem_filter,
    testLimit,decide_eq_true_eq,modes_list,y_values,Prod.mk.injEq,corridorStream]
  constructor
  · rintro ⟨⟨t,c⟩,m,f,g,y,⟨room,h⟩,rfl,rfl⟩
    exact ⟨t,c,f,y,m,g,room,fun _ le => price_break _ _ _ _ _ _ le h,rfl,rfl⟩
  · rintro ⟨t,c,f,y,m,g,room,h,rfl,rfl⟩
    exact ⟨(t,c),m,f,g,y,⟨room,h y (Nat.le_refl _)⟩,rfl,rfl⟩
#print axioms chain_calls
end Scan
end P2775Temporal
