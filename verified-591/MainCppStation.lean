import MainCppPicks
import PaymentValue
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {r : Layer} {t : EntryState} {rs : List Layer} {p : Pick} {B : Nat}

def CppSorted (rs : List Layer) := ∀ r∈rs, r.side.Pairwise (· ≤ ·)

theorem cpp_prefix_read (ord : r.side.Pairwise (· ≤ ·)) (k : Nat) (cap : k≤r.side.length) :
    (cppPrefix r.side)[k]?.getD 0=(r.side.take k).sum := by
  have e : ordered r.side=r.side :=
    List.Perm.eq_of_sorted (le:=fun a b : Nat => a≤b) (fun _ _ _ _ => Nat.le_antisymm)
      (nearest_order id _) ord (nearest_perm id _)
  rw [cppPrefix,e,(running_spec _ _).2 k cap]
  simp
#print axioms cpp_prefix_read

theorem cpp_donation (h : p.give≤t.need.toNat) (r : Layer) :
    let give := p.give
    let take := if give≠0 ∧ r.realHole=true then 1 else 0
    let center := if r.realHole=true ∨ (r.idx=1 ∧ t.need=true) then 1 else 0
    dc r p=take ∧ ds r p=give-take ∧ own r t p=center-take ∧ take≤center := by
  have one : t.need.toNat≤1 := by cases t.need <;> decide
  rcases (show p.give=0 ∨ p.give=1 by omega) with e|e <;>
    cases a : r.realHole <;> simp [own,ds,dc,e,a]
#print axioms cpp_donation

def cppStationArg (r : Layer) (t : EntryState) (v : Nat) (p : Pick) :=
  let v0 := v+p.give*(r.idx-1)
  let N := t.need.toNat-p.give
  let cnt := 1+p.stop
  let a1 := t.a-p.x+p.stop*t.l
  let K := t.a+t.l-p.x+p.y
  let b0 := t.b+own r t p-(cnt:Int)+p.x
  let extra := p.stop*3+(if p.y=2 then 1 else 0)
  let dis := if p.stop≠0 ∧ p.x<cnt then 2 else 0
  let fee := v0+(cppPrefix r.side)[p.m+ds r p]?.getD 0+extra-(if p.m>0 then dis else 0)
  cppArgs a1 K (b0+p.m) (decide (0<N)) fee

theorem cpp_station_arg (g : Legal r t p) (ord : r.side.Pairwise (· ≤ ·)) (v : Nat) :
    cppStationArg r t v p=(out r t p,v+localFee r p) := by
  have a := g.available
  have bit := g.bit
  have n : decide (0<t.need.toNat-p.give)=(out r t p).need := by
    have b := g.balance.2
    cases e : (out r t p).need <;> rw [e] at b <;> simp at b ⊢ <;> omega
  unfold cppStationArg
  dsimp only
  rw [cpp_prefix_read ord _ g.capacity,n]
  have eq : (if p.m>0 then if p.stop≠0 ∧ p.x<1+p.stop then 2 else 0 else 0 : Nat)=
      (if p.stop=1 ∧ p.m>0 ∧ p.x<1+p.stop then 2 else 0) := by
    repeat' first | omega | split
  rw [eq]
  rcases (show p.stop=0 ∨ p.stop=1 by omega) with h|h <;>
    simp [cppArgs,out,h,localFee] <;> repeat' first | constructor | omega | split
#print axioms cpp_station_arg

def cppStation (r : Layer) (rs : List Layer) (L : Calls) : Calls :=
  L.flatMap fun (t,v) => (cppPicks r rs t).map (cppStationArg r t v)

theorem cpp_station_raw (inner : r.terminal=false) (bit : r.canStop≤1)
    (ord : r.side.Pairwise (· ≤ ·)) (L : Calls) :
    cppStation r rs L=L.flatMap fun (t,c) =>
      (picks r rs t).map fun p => (out r t p,c+localFee r p) := by
  unfold cppStation
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨t,c⟩ _
  dsimp only
  rw [cpp_picks]
  apply List.map_congr_left
  intro p m
  exact cpp_station_arg ((station_loops inner bit).mp (picks_spec.mp m)).1 ord c
#print axioms cpp_station_raw

theorem cpp_station (inner : r.terminal=false) (bit : r.canStop≤1)
    (ord : r.side.Pairwise (· ≤ ·)) (L : Calls) (bud : B≤infCost) :
    cppSaved B rs (cppStation r rs L)=stationCalls L B r rs := by
  rw [cpp_station_raw inner bit ord,cpp_saved_flat]
  unfold stationCalls
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨t,c⟩ _
  simp only [cppSaved,List.filter_map,List.map_map,Function.comp_def,cpp_guard bud,cpp_post]
#print axioms cpp_station

theorem cpp_station_fits (inner : r.terminal=false) (bit : r.canStop≤1)
    (ord : r.side.Pairwise (· ≤ ·)) {L : Calls} {x : EntryState × Nat}
    (h : x∈cppStation r rs L) : Fits rs x.1 := by
  rw [cpp_station_raw inner bit ord] at h
  obtain ⟨⟨t,v⟩,_,m⟩ := List.mem_flatMap.mp h
  obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
  exact ((station_loops inner bit).mp (picks_spec.mp mp)).2
#print axioms cpp_station_fits
end Scan
end P2775Temporal
