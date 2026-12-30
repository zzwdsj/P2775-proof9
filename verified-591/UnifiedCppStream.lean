import UnifiedCppTables
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys

variable {n K H i j B : Nat} {r : Layer} {cs rs : List Layer} {L : Calls}
variable {a : ForwardTables} {g h : CheckCall}

theorem push_congr (init : Option Label) (K H : Nat) (l : Calls)
    (eq : ∀ x∈l, g x=h x) (start : Option LiveRows) :
    l.foldl (pushChecked init K H g) start=l.foldl (pushChecked init K H h) start := by
  induction l generalizing start with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons,List.foldl_cons,ih (fun _ m => eq _ (.tail _ m))]
    simp only [pushChecked,eq x (.head _)]
#print axioms push_congr

theorem live_congr (init : Option Label) (K H : Nat) (l : Calls)
    (eq : ∀ x∈l, g x=h x) (loc : Locations) :
    liveSegment init K H g loc l=liveSegment init K H h loc l := by
  unfold liveSegment
  rw [push_congr init K H l eq]
#print axioms live_congr

def stationLive (a : ForwardTables) (init : Option Label) (K H i B : Nat)
    (r : Layer) (loc : Locations) (L : Calls) :=
  liveSegment init K H (atGuard a i B) loc
    (stationAt r (a.count targets (i+1)) (a.count holes (i+1)) L)

theorem CppAt.station_live (f : CppAt n K H i (r::rs) L) (st : Station r)
    (bit : r.canStop≤1) (bud : B≤infCost) (u : Located a n i (r::rs)) (init : Option Label) :
    stationLive a init K H i B r blank.loc L=
      some (switchRow (cppSaved B rs (cppStation r rs L)),blank.loc) := by
  have v := Located.next (cs:=[r]) (rs:=rs) u
  rw [stationLive,v.station,live_congr init K H _ (h:=cppGuard B rs)
    (fun x m => v.guard _ _ (f.station_columns st bit x m))]
  exact live_segment init (f.station_cert st bit bud)
#print axioms CppAt.station_live

-- A failed y test terminates only the current donation mode. Successful
-- items run the second guard inside save, including when budget is INF.
def writeYs (init : Option Label) (K H : Nat) (g : CheckCall) :
    Calls → Option LiveRows → Option LiveRows
  | [],s => s
  | x::xs,s => if g x then writeYs init K H g xs (pushChecked init K H g s x) else s

theorem write_ys (init : Option Label) (K H : Nat) (l : Calls)
    (eq : ∀ x∈l, g x=h x) (s : Option LiveRows) :
    writeYs init K H g l s=(l.takeWhile h).foldl (pushChecked init K H h) s := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    rw [writeYs,List.takeWhile_cons,eq x (.head _)]
    split
    · rw [List.foldl_cons,ih (fun _ m => eq _ (.tail _ m))]
      simp only [pushChecked,eq x (.head _)]
    · rfl
#print axioms write_ys

-- Stream one cache lookup and its y writes before the next lookup.
def streamModes (init : Option Label) (K H i n T F : Nat) (on : Bool)
    (cs : List Layer) (g : CheckCall) : FriendCache → List Request →
    Option LiveRows → Option LiveRows
  | _,[],s => s
  | cache,x::xs,s =>
    let z := cppRead on i n cs x cache
    let ys := yAt i T F cs (x,z.1)
    streamModes init K H i n T F on cs g z.2 xs (writeYs init K H g ys s)

theorem stream_modes (init : Option Label) (K H i n B : Nat) (on : Bool)
    (cs rs : List Layer) (cache : FriendCache) (xs : List Request) (s : Option LiveRows)
    (ok : ∀ e∈(cppEvents on i n cs cache xs).1,
      ∀ x∈cppY i infCost cs rs e, g x=cppGuard B rs x) :
    streamModes init K H i n (rs.map targets).sum (rs.map holes).sum on cs g cache xs s=
      ((cppEvents on i n cs cache xs).1.flatMap (cppY i B cs rs)).foldl
        (pushChecked init K H (cppGuard B rs)) s := by
  induction xs generalizing cache s with
  | nil => rfl
  | cons x xs ih =>
    simp only [cppEvents] at ok ⊢
    rw [streamModes,List.flatMap_cons,List.foldl_append,
      ih _ _ (fun e m => ok e (.tail _ m)),write_ys (h:=cppGuard B rs) _ _ _ _
        (by rw [y_all]; exact ok _ (.head _)),y_at]
#print axioms stream_modes

def chainLive (a : ForwardTables) (init : Option Label) (K H i n B : Nat)
    (cs : List Layer) (loc : Locations) (L : Calls) : Option (Calls × Locations) := do
  let j := i+cs.length-1
  let z ← streamModes init K H i n (a.count targets (j+1)) (a.count holes (j+1))
    (decide (8≤cs.length ∧ 64≤L.length)) cs (atGuard a j B) (fun _ => -1)
    (cppQueries i cs L) (some (liveStart init loc))
  liveAdvance K H z.buf 0 z.loc z.keys

theorem CppAt.chain_live (f : CppAt n K H i (cs++rs) L) (ne : cs≠[])
    (pl : ∀ r∈cs, Plain r) (bud : B≤infCost) (u : Located a n i (cs++rs))
    (init : Option Label) :
    chainLive a init K H i n B cs blank.loc L=
      some (switchRow (cppSaved B rs (cppCorridor i n B cs rs L)),blank.loc) := by
  let j := i+cs.length-1
  have v : Located a n (j+1) rs := by
    have := f.pos
    rw [show j+1=i+cs.length by unfold j; omega]
    exact u.next
  have ok : ∀ e∈(cppBatch i n cs L).1, ∀ x∈cppY i infCost cs rs e,
      atGuard a j B x=cppGuard B rs x := by
    intro e m x h
    have test := f.chain_tested ne pl x (List.mem_flatMap.mpr ⟨e,m,h⟩)
    exact v.guard B x (f.columns test.2)
  have goal := live_segment init (f.chain_cert ne pl bud)
  unfold chainLive
  dsimp only
  rw [v.counts,v.counts,stream_modes init K H i n B (decide (8≤cs.length ∧ 64≤L.length)) cs rs
    (fun _ => -1) (cppQueries i cs L) _ ok]
  exact goal
#print axioms CppAt.chain_live
end Scan
end P2775Temporal
