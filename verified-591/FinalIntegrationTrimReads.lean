import FinalIntegrationActualSaves
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

variable {n K H i j B : Nat} {rs cs : List Layer} {raw L : Calls}

theorem columns_of_cells (u : Located a n (j+1) rs) (t : EntryState)
    (v : ∀ c∈operands j t, LBCell.valid a c) : CppColumns n t := by
  have sz := u.size
  unfold CppColumns right left
  unfold operands at v
  split at v
  · have h := v _ (.head _)
    simp only [LBCell.valid] at h
    omega
  · have x := v _ (.head _)
    have y := v _ (.tail _ (.head _))
    simp only [LBCell.valid] at x y
    omega
#print axioms columns_of_cells

def ScoreRead (a : ForwardTables) (j : Nat) (rs : List Layer) (x : Item) :=
  let k := x.1.a+x.1.l
  let w := (x.2:Int)+a.read j x.1
  (∀ c∈operands j x.1, LBCell.valid a c) ∧
    a.read j x.1=lower rs x.1 ∧ Machine k ∧ Machine w ∧ Machine (w-k) ∧
    Machine x.1.b ∧ Machine (-x.1.b) ∧ Machine x.1.b.natAbs ∧
    Machine (w-k-x.1.b.natAbs) ∧ w-k-x.1.b.natAbs=scoreAt a j x

theorem score_read (u : Located a n (j+1) rs) (small : n<1000) (x : Item)
    (s : ScoreOK rs x) (v : ∀ c∈operands j x.1, LBCell.valid a c) : ScoreRead a j rs x := by
  have col := columns_of_cells u x.1 v
  have eq := (u.at_row _ col).2
  obtain ⟨b,t,d,r,g,f,e,_⟩ := s
  refine ⟨v,eq,?_,by rw [eq]; exact r,by rw [eq]; exact g,b,t,d,by rw [eq]; exact f,?_⟩
  · unfold CppColumns right at col
    unfold Machine; omega
  · simp only [scoreAt,eq]
    exact e
#print axioms score_read

-- The kept prefix is followed by the already read gap and the unexamined suffix.
-- The load precedes the possible store even when c=i.
def TrimReads (a : ForwardTables) (j C size : Nat) : Calls → Calls → Calls → Prop
  | done,gap,[] => done.length+gap.length=size ∧ done.length≤size ∧ Machine done.length
  | done,gap,x::xs =>
    let i := done.length+gap.length
    let c := done.length
    let mem := done++gap++x::xs
    Index i size ∧ mem[i]?=some x ∧ c≤i ∧ i+1≤size ∧
    if scoreAt a j x≤C then
      Index c size ∧ Machine ((c:Int)+1) ∧ c+1≤i+1 ∧
      mem.set c x=(done++[x])++(gap++[x]).tail++xs ∧
      TrimReads a j C size (done++[x]) (gap++[x]).tail xs
    else TrimReads a j C size done (gap++[x]) xs

theorem overwrite_gap (done gap xs : Calls) (x : Item) :
    (done++gap++x::xs).set done.length x=(done++[x])++(gap++[x]).tail++xs := by
  induction done with
  | nil => cases gap <;> simp
  | cons y ys ih => simpa only [List.cons_append,List.length_cons,List.set_cons_succ] using congrArg (List.cons y) ih
#print axioms overwrite_gap

theorem trim_reads (a : ForwardTables) (j C size : Nat) (done gap xs : Calls)
    (len : done.length+gap.length+xs.length=size) (cap : size≤72000000) :
    TrimReads a j C size done gap xs := by
  induction xs generalizing done gap with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    exact ⟨len,by omega,by unfold Machine; omega⟩
  | cons x xs ih =>
    rw [List.length_cons] at len
    have t := (narrow (i:=done.length+gap.length) (c:=done.length) cap (by omega) (by omega)).2.2.2
      (by omega)
    rw [TrimReads]
    refine ⟨t.1,?_,by omega,by omega,?_⟩
    · rw [List.getElem?_append_right (by simp),List.length_append,Nat.sub_self]
      rfl
    · split
      · exact ⟨t.2.1,t.2.2.2,t.2.2.1,overwrite_gap ..,ih _ _ (by simp; omega)⟩
      · exact ih _ _ (by simp; omega)
#print axioms trim_reads

theorem trim_count (a : ForwardTables) (j C : Nat) (done gap xs : Calls) :
    (trimLive a j C done gap xs).length=
      done.length+(xs.filter fun x => decide (scoreAt a j x≤C)).length := by
  induction xs generalizing done gap with
  | nil => simp [trimLive]
  | cons x xs ih =>
    rw [trimLive,List.filter_cons]
    split <;> rename_i h <;> simp [h,ih] <;> omega
#print axioms trim_count

def TrimCover (a : ForwardTables) (n K H : Nat) (v : Part) := match v with
  | .co i B p cs tail L =>
    let j := i+cs.length-1
    let cur := outputRows i n B cs tail L
    let C := limitAt a i n p cs cur B
    (∀ x∈cur, ScoreRead a j tail x) ∧
    (C<B → TrimReads a j C cur.length [] [] cur ∧
      let c := (cur.filter fun x => decide (scoreAt a j x≤C)).length
      c≤cur.length ∧ Machine c ∧
      ∃ l : Log, expand a zeroed n K H v=l++scanScores a j (some C) cur 0 0++[Op.vector "cur" (.resize c)])
  | _ => True

theorem corridor_trim {p : Trials} (loc : Located a n (i+cs.length-1+1) rs) (small : n<1000)
    (ok : checked a n K H (.co i B p cs rs L)) : TrimCover a n K H (.co i B p cs rs L) := by
  let j := i+cs.length-1
  let cur := outputRows i n B cs rs L
  let C := limitAt a i n p cs cur B
  have cap : cur.length≤36000000 := ok.2.2.2.1.1.2.2.1
  refine ⟨fun x m => score_read loc small x (ok.2.2.2.2.1 x m).1 (ok.2.2.2.2.1 x m).2,?_⟩
  intro lt
  have le := List.length_filter_le (fun x => decide (scoreAt a j x≤C)) cur
  refine ⟨trim_reads a j C cur.length [] [] cur (by simp) (by omega),le,?_,?_⟩
  · change Machine ((cur.filter fun x => decide (scoreAt a j x≤C)).length:Int)
    unfold Machine; omega
  · simp only [expand,if_pos lt,trim_count,List.length_nil,Nat.zero_add,← List.append_assoc]
    exact ⟨_,rfl⟩
#print axioms corridor_trim

end P2775Temporal.Scan.FinalIntegration
