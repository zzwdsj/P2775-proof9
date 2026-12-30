import FinalIntegrationRounds
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

inductive Part where
  | stop
  | last (r : Layer) (B : Nat) (L : Calls)
  | st (i B : Nat) (r : Layer) (tail : List Layer) (L : Calls)
  | co (i B : Nat) (p : Trials) (cs tail : List Layer) (L : Calls)

def outputRows (i n B : Nat) (cs tail : List Layer) (L : Calls) :=
  switchRow (cppSaved B tail (cppCorridor i n B cs tail L))

def pieces (a : ForwardTables) (n i : Nat) (p : Trials) {rs : List Layer}
    (q : LoopPlan rs) (L : Calls) (B : Nat) : List Part :=
  if L.isEmpty then [.stop] else
  match q with
  | .last (r:=r) _ => [.last r B L]
  | .station (r:=r) (rs:=tail) _ _ t =>
    .st i B r tail L :: pieces a n (i+1) p t
      (switchRow (cppSaved B tail (cppStation r tail L))) B
  | .chain (cs:=cs) (rs:=tail) _ _ _ t =>
    let cur := outputRows i n B cs tail L
    let C := limitAt a i n p cs cur B
    .co i B p cs tail L :: (if C<B then pieces a n (i+cs.length) (updateTrials p B C)
      t (trimLive a (i+cs.length-1) C [] [] cur) C else pieces a n (i+cs.length) p t cur B)

def expand (a : ForwardTables) (init : Option Label) (n K H : Nat) : Part → Log
  | .stop => [.test "cur.empty" true]
  | .last r B L => [.test "i==D" true]++prefixOps "p" r.side++(terminal r B infCost L).1++
      [.vector "cur" (.clear L.length),.vector "p" .drop,.test "i<=D" false]
  | .st i B r _ L => [.test "i==D" false,.test "side.size" true] ++
      (station a init K H i B r blank.loc L).1 ++ [.vector "p" .drop]
  | .co i B p cs tail L =>
    let j := i+cs.length-1
    let cur := outputRows i n B cs tail L
    let C := limitAt a i n p cs cur B
    [.test "i==D" false,.test "side.size" false,.calc "corridor" [i,j]] ++
      (chain a init K H i n B cs blank.loc L).1 ++ limitOps a i n p cs cur B ++
      if C<B then [.calc "budget" [C]]++scanScores a j (some C) cur 0 0++
        [.vector "cur" (.resize (trimLive a j C [] [] cur).length)] else []

variable {n K H i B : Nat} {rs : List Layer} {L : Calls}

theorem expand_eq (q : LoopPlan rs) (f : CppAt n K H i rs L) (u : Located a n i rs)
    (bud : B≤infCost) (p : Trials) (init : Option Label) :
    (pieces a n i p q L B).flatMap (expand a init n K H)=
      (TraceFinal.forward a init n K H i p q L B blank.loc).1 := by
  induction q generalizing i L B p with
  | last =>
    rw [pieces,TraceFinal.forward]
    split <;> simp [expand]
  | @station r tail g bit q ih =>
    rw [pieces,TraceFinal.forward]
    split
    · rfl
    obtain ⟨eq,next⟩ := f.station g bit bud
    have v := Located.next (cs:=[r]) (rs:=tail) u
    simp only [expand,List.flatMap_cons,pre,bindRun,station_val,f.station_live g bit bud u init,
      eq,ih next v bud p,List.append_assoc]
  | @chain cs tail ne pl edge q ih =>
    rw [pieces,TraceFinal.forward]
    split
    · rfl
    obtain ⟨eq,next,_⟩ := f.chain ne pl bud
    have sc := f.scores ne pl edge bud u
    rw [eq] at sc
    simp only [List.flatMap_cons,expand,outputRows,pre,bindRun,(cpp_span pl edge).1,
      chain_val,f.chain_live ne pl bud u init,scores_trim sc,List.nil_append,eq,cpp_trim]
    split
    · rename_i lt
      rw [ih (next.reduce _) u.next (Nat.le_trans (Nat.le_of_lt lt) bud)]
      simp only [pre,List.append_assoc]
    · rw [ih next u.next bud]
      simp only [List.append_assoc,List.nil_append]
#print axioms expand_eq

def batchOf (n K H : Nat) : Part → Option Phys.Batch
  | .st _ B r tail L => some (produced K H (cppSaved B tail (cppStation r tail L)))
  | .co i B _ cs tail L => some (produced K H (cppSaved B tail (cppCorridor i n B cs tail L)))
  | _ => none

def trimOf (a : ForwardTables) (n : Nat) : Part → Option Nat
  | .st .. => some 0
  | .co i B p cs tail L =>
    let cur := outputRows i n B cs tail L
    let C := limitAt a i n p cs cur B
    let next := if C<B then trimLive a (i+cs.length-1) C [] [] cur else cur
    some (cur.length-next.length)
  | _ => none

def charge (n : Nat) : Part → Nat
  | .stop => 0
  | .last r _ L => prefixFee r.side.length+2*L.length+4
  | .st _ B r tail L => stationFee L B r tail
  | .co _ B _ cs tail L => corridorFee n L B cs tail

def Matches (a : ForwardTables) (n K H : Nat) (l : List Part) (bs : List Phys.Batch)
    (v : Nat × List Nat) :=
  l.filterMap (batchOf n K H)=bs ∧ l.filterMap (trimOf a n)=v.2 ∧ (l.map (charge n)).sum=v.1

theorem matches_eq (q : LoopPlan rs) (f : CppAt n K H i rs L) (u : Located a n i rs)
    (bud : B≤infCost) (p p' : Trials) (same : i=1 → p=p') :
    Matches a n K H (pieces a n i p q L B) (schedule n K H p' q L B)
      (Phys.forward n p' q L B) := by
  induction q generalizing i L B p with
  | last =>
    rw [pieces,schedule,Phys.forward]
    split <;> simp [Matches,batchOf,trimOf,charge]
  | @station r tail g bit q ih =>
    rw [pieces,schedule,Phys.forward]
    split
    · exact ⟨rfl,rfl,rfl⟩
    have := f.pos
    obtain ⟨eq,next⟩ := f.station g bit bud
    obtain ⟨x,y,z⟩ := ih next (Located.next (cs:=[r]) (rs:=tail) u) bud p (by intro; omega)
    simp only [Matches,List.filterMap_cons,List.map_cons,List.sum_cons,batchOf,trimOf,charge,
      eq,x,y,z,true_and]
  | @chain cs tail ne pl edge q ih =>
    rw [pieces,schedule,Phys.forward]
    split
    · exact ⟨rfl,rfl,rfl⟩
    have pos := f.pos
    have len := List.length_pos_iff.mpr ne
    obtain ⟨eq,next,_⟩ := f.chain ne pl bud
    have sc := f.scores ne pl edge bud u
    rw [eq] at sc
    have ce := cached_calls (B:=B) (rs:=tail) (f.frame.flow f.tk f.hh) pl ne
    simp only [Matches,List.filterMap_cons,List.map_cons,List.sum_cons,batchOf,trimOf,charge,
      outputRows,scores_trim sc,scores_limit sc,eq,List.nil_append,cpp_trim,ce,
      cpp_current_limit pos (cpp_order_left f.order) ne n p p' same]
    split
    · rename_i lt
      obtain ⟨x,y,z⟩ := ih (next.reduce (cppPolicy n p' cs tail (switchRow (chainCalls L B cs tail)) B)) u.next (Nat.le_trans (Nat.le_of_lt lt) bud)
        (updateTrials p B (cppPolicy n p' cs tail (switchRow (chainCalls L B cs tail)) B)) (by intro; omega)
      simp only [x,y,z,true_and]
    · obtain ⟨x,y,z⟩ := ih next u.next bud p (by intro; omega)
      simp only [x,y,z,true_and]
#print axioms matches_eq
end P2775Temporal.Scan.FinalIntegration
