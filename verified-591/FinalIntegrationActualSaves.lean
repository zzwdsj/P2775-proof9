import FinalIntegrationSaveOrder
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

variable {n K H i j B : Nat} {rs cs : List Layer} {raw L : Calls}

theorem OrderedSaves.after {s t l es} (h : OrderedSaves a K H j B l s es t) (p : Log) :
    OrderedSaves a K H j B l s (es++p) t := by
  simpa only [List.append_nil] using h.join (.done t p)
#print axioms OrderedSaves.after

theorem OrderedSaves.advance {s l} {q : TraceFinal.Run (Option LiveRows)}
    (h : OrderedSaves a K H j B l s q.1 q.2) (old : Nat) :
    OrderedSaves a K H j B l s (bindRun q (TraceFinal.advance K H old)).1 q.2 := by
  unfold bindRun
  split
  · exact h
  · exact h.after _
#print axioms OrderedSaves.advance

def RowCalls (a : ForwardTables) (K H j B : Nat) (rs : List Layer) (raw : Calls) (es : Log) :=
  let start := some (liveStart zeroed blank.loc)
  (∃ t, OrderedSaves a K H j B raw start es t) ∧
  ∀ l x r, raw=l++x::r →
    let xs := cppSaved B rs l
    let st := xs.foldl (storeAdd K H) blank
    ∃ buf, let s := LiveRows.mk st.keys st.loc buf
           l.foldl (pushChecked zeroed K H (atGuard a j B)) start=some s ∧
           Writes zeroed K H xs st buf ∧ Models buf st ∧
           (∃ left right, es=left++(TraceFinal.save a zeroed K H j B s x).1++right) ∧
           (gate a j B x).2=cppGuard B rs x ∧
           (∀ c∈gateCells B j x.1, LBCell.valid a c) ∧
           (if B<infCost then a.read j x.1=lower rs x.1 ∧ Machine ((x.2:Int)+a.read j x.1)
            else (gate a j B x).1=[.test "budget<INF" false]) ∧
           if cppGuard B rs x then
             (TraceFinal.save a zeroed K H j B s x).1=
               (.arg "save" x::(gate a j B x).1)++(TraceFinal.push zeroed K H s x).1 ∧
             CheckedPush K H s x
           else TraceFinal.save a zeroed K H j B s x=(.arg "save" x::(gate a j B x).1,some s)

theorem checked_prefix (p : prefixOK a n K H j B rs raw) (g : Guarded a j rs raw)
    (tk : K≤999) (hh : H≤999) {es t}
    (h : OrderedSaves a K H j B raw (some (liveStart zeroed blank.loc)) es t) :
    RowCalls a K H j B rs raw es := by
  refine ⟨⟨_,h⟩,?_⟩
  intro l x r cut xs st
  have hist := (p.2 l.length).1 zeroed
  rw [cut,List.take_left] at hist
  obtain ⟨buf,eq,wr,ok,mo,_⟩ := hist
  have atX := h.at_call l r x cut
  dsimp only at atX
  rw [eq] at atX
  obtain ⟨v,cells,guard⟩ := prefix_gate g (by rw [cut]; exact List.mem_append_right _ (.head _)) B (x:=x)
  refine ⟨buf,eq,wr,mo,atX,v,cells,guard,?_⟩
  split
  · rename_i yes
    exact ⟨by simp only [TraceFinal.save,v,yes,if_true,pre],checked_push p g tk hh cut yes wr ok mo⟩
  · rename_i no
    simp [TraceFinal.save,v,no,pre]
#print axioms checked_prefix

def SaveCover (a : ForwardTables) (n K H : Nat) (part : Part) :=
  let es := expand a zeroed n K H part
  match part with
  | .st i B r tail L => RowCalls a K H i B tail (cppStation r tail L) es
  | .co i B _ cs tail L => RowCalls a K H (i+cs.length-1) B tail (cppCorridor i n B cs tail L) es
  | _ => True

theorem corridor_guard (g : Guarded a j rs (cppCorridor i n infCost cs rs L)) (B : Nat) :
    Guarded a j rs (cppCorridor i n B cs rs L) := by
  intro x m
  obtain ⟨e,h,t⟩ := List.mem_flatMap.mp m
  apply g
  refine List.mem_flatMap.mpr ⟨e,h,?_⟩
  rw [← y_at] at t
  rw [← y_all]
  exact (List.takeWhile_sublist _).subset t
#print axioms corridor_guard

theorem station_saves {r : Layer} (loc : Located a n (i+1) rs) (tk : K≤999) (hh : H≤999)
    (ok : checked a n K H (.st i B r rs L)) : SaveCover a n K H (.st i B r rs L) := by
  let c := stationCode r (a.count targets (i+1)) (a.count holes (i+1)) L
  have h := interpret_order a K H i B c (some (liveStart zeroed blank.loc))
  have e : commits c=cppStation r rs L := (station_raw ..).trans (loc.station ..)
  rw [e] at h
  have g := (h.advance L.length).before (prefixOps "p" r.side)
  exact checked_prefix ok.2.2 ok.2.1 tk hh ((g.before [.test "i==D" false,.test "side.size" true]).after
    [.vector "p" .drop])
#print axioms station_saves

theorem corridor_saves {p : Trials} (loc : Located a n (i+cs.length-1+1) rs)
    (tk : K≤999) (hh : H≤999) (ok : checked a n K H (.co i B p cs rs L)) :
    SaveCover a n K H (.co i B p cs rs L) := by
  let j := i+cs.length-1
  let on := decide (8≤cs.length ∧ 64≤L.length)
  have g := ok.2.2.1
  have tests : ∀ e∈(cppBatch i n cs L).1, ∀ x∈cppY i infCost cs rs e, atGuard a j B x=cppGuard B rs x := by
    intro e m x mx
    rw [← gate_val]
    exact (prefix_gate g (List.mem_flatMap.mpr ⟨e,m,mx⟩) B).1
  have h := modes_order a K H i n j B on cs rs (fun _ => -1) (cppQueries i cs L)
    (some (liveStart zeroed blank.loc)) tests
  rw [← loc.counts targets,← loc.counts holes] at h
  have t := h.advance L.length
  apply checked_prefix ok.2.2.2.1 (corridor_guard g B) tk hh
  exact ((((t.before _).after [.vector "cache" .drop]).before _).after _).after _
#print axioms corridor_saves

end P2775Temporal.Scan.FinalIntegration
