import RushFrontSafeWhole
namespace P2775Temporal.Scan.FinalIntegration.RushFrontSafe
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {n K H i j B C : Nat} {rs cs : List Layer} {raw L : Calls}

-- The corridor uses the unpruned list here. In particular the failing
-- lower-bound probe immediately before break is covered.
def ProbeSafe (a : ForwardTables) (j B : Nat) (rs : List Layer) (raw : Calls) :=
  ∀ x∈raw, (gate a j B x).2=cppGuard B rs x ∧
    if B<infCost then
      80≤a.n ∧ (∀ c∈operands j x.1, c.valid a) ∧
      a.read j x.1=lower rs x.1 ∧ Machine ((x.2:Int)+a.read j x.1) ∧
      (gate a j B x).1=[.test "budget<INF" true,probeLB a j x.1,
        .calc "val+lower" [x.2,a.read j x.1,(x.2+a.read j x.1:Nat)],
        .test ">budget" (decide (x.2+a.read j x.1>B))]
    else (gate a j B x).1=[.test "budget<INF" false]

theorem probes (g : Guarded a j rs raw) (active : B<infCost → 80≤a.n) :
    ProbeSafe a j B rs raw := by
  intro x m
  obtain ⟨e,v,h⟩ := prefix_gate g m B
  refine ⟨e,?_⟩
  split
  · rename_i finite
    rw [if_pos finite] at h
    rw [gateCells,if_pos finite] at v
    exact ⟨active finite,v,h.1,h.2,by rw [gate,if_pos finite]⟩
  · rename_i off
    rw [if_neg off] at h
    exact h
#print axioms probes

def LayerRun (a : ForwardTables) (n K H : Nat) : Part → Prop
  | .st i B r rs L =>
    Station r ∧ r.canStop≤1 ∧ CppAt n K H i (r::rs) L ∧ Located a n (i+1) rs ∧
    ProbeSafe a i B rs (cppStation r rs L) ∧
    (station a zeroed K H i B r blank.loc L).2=
      some (switchRow (cppSaved B rs (cppStation r rs L)),blank.loc)
  | .co i B p cs rs L =>
    let j := i+cs.length-1
    let cur := outputRows i n B cs rs L
    let C := limitAt a i n p cs cur B
    CppAt n K H i (cs++rs) L ∧ Located a n (j+1) rs ∧
    ProbeSafe a j B rs (cppCorridor i n infCost cs rs L) ∧
    (chain a zeroed K H i n B cs blank.loc L).2=some (cur,blank.loc) ∧
    ((scoreGate i n p cs cur B=true ∨ C<B) → 80≤a.n) ∧
    (∀ e∈(cppBatch i n cs L).1, gatePass a i B cs e=cppY i B cs rs e)
  | .last r _ L => CppAt n K H r.idx [r] L
  | .stop => True

theorem layers (q : LoopPlan rs) (f : CppAt n K H i rs L) (u : Located a n i rs)
    (p : Trials) (bud : B≤infCost) (on : B<infCost → 80≤a.n) :
    ∀ v∈pieces a n i p q L B, LayerRun a n K H v := by
  induction q generalizing i L p B with
  | @last r h =>
    rw [pieces]
    split
    · intro v m; obtain rfl := List.mem_singleton.mp m; trivial
    intro v m; obtain rfl := List.mem_singleton.mp m
    rw [LayerRun,(consecutive_cons.mp f.order).1]
    exact f
  | @station r tail st bit t ih =>
    rw [pieces]
    split
    · intro v m; obtain rfl := List.mem_singleton.mp m; trivial
    have loc := Located.next (cs:=[r]) (rs:=tail) u
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨st,bit,f,loc,probes (guarded (cs:=[r]) (rs:=tail) f loc (f.station_tested st bit)) on,
        (station_val ..).trans (f.station_live st bit bud u zeroed)⟩
    obtain ⟨eq,next⟩ := f.station st bit bud
    rw [eq] at m
    exact ih next loc p bud on _ m
  | @chain cs tail ne pl edge t ih =>
    rw [pieces]
    split
    · intro v m; obtain rfl := List.mem_singleton.mp m; trivial
    have pos := f.pos
    have loc : Located a n (i+cs.length-1+1) tail := by
      rw [show i+cs.length-1+1=i+cs.length by omega]
      exact u.next
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · refine ⟨f,loc,probes (guarded f loc (f.chain_tested ne pl)) on,
        (chain_val ..).trans (f.chain_live ne pl bud u zeroed),?_,y_pass f u ne pl B⟩
      rw [u.size]
      intro h
      rcases h with g|lt
      · exact (of_decide_eq_true g).1
      · simp only [limitAt] at lt
        split at lt
        · rename_i g; exact g.1
        · omega
    obtain ⟨eq,next,_⟩ := f.chain ne pl bud
    have sc := f.scores ne pl edge bud u
    simp only [outputRows,scores_trim sc,List.nil_append,cpp_trim] at m
    rw [eq] at m
    split at m
    · rename_i lt
      have act : 80≤a.n := by
        rw [u.size]
        simp only [limitAt] at lt
        split at lt
        · rename_i g; exact g.1
        · omega
      exact ih (next.reduce _) u.next _ (Nat.le_trans (Nat.le_of_lt lt) bud) (fun _ => act) _ m
    · exact ih next u.next _ bud on _ m
#print axioms layers

theorem round_access (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (d : StageData) (m : d∈roundsUsed j) :
    ∀ v∈segments j a d, LayerRun a T.vertices.length (a.count targets 1) (a.count holes 1) v := by
  have bud := stage_bound j m
  have on : d.2<infCost → 80≤a.n := by
    rw [u.size]
    intro lt
    unfold roundsUsed at m
    split at m
    · assumption
    · rw [Phys.stages] at m
      rcases List.mem_cons.mp m with rfl|m
      · exact False.elim (Nat.lt_irrefl _ lt)
      · split at m <;> contradiction
  unfold segments inputCalls
  rw [entries_val,j.entry_at u bud,j.xor_entries,u.counts,u.counts]
  exact layers _ (j.cpp_at _) u _ bud on
#print axioms round_access

theorem execution_access (b : Board I W) {es : Log} {v : Int} {out : String}
    (r : Executes b zeroed es v out) :
    ForwardAudit b es v out ∧
    ∀ (f : W.holes W.robot=true) (ne : W.robot≠I.t),
      let j := b.job f ne
      let a := I.tables (line I W) W.holes
      ∀ d∈roundsUsed j, ∀ part∈segments j a d,
        LayerRun a I.tree.vertices.length (a.count targets 1) (a.count holes 1) part := by
  exact ⟨audit b r,fun f ne => round_access _ (I.located b.start (I.path_spec b.start) W.holes)⟩
#print axioms execution_access

theorem station_fee {r : Layer} (safe : PartSafe a n K H (.st i B r rs L))
    (run : LayerRun a n K H (.st i B r rs L)) (x : Item) (mx : x∈L) (p : Pick)
    (mp : p∈cppPicks r rs x.1) :
    let k := p.m+ds r p
    let w := (cppPrefix r.side)[k]?.getD 0
    let v := x.2+p.give*(r.idx-1)
    let extra := p.stop*3+(if p.y=2 then 1 else 0)
    let dis : Nat := if p.stop≠0 ∧ p.x<1+p.stop then 2 else 0
    let rebate : Nat := if p.m>0 then dis else 0
    Index k (cppPrefix r.side).length ∧ (cppPrefix r.side)[k]?=some w ∧
      Machine ((v:Int)+w) ∧ Machine ((v:Int)+w+extra) ∧
      Machine ((v:Int)+w+extra-rebate) ∧
      (v:Int)+w+extra-rebate=↑(cppStationArg r x.1 x.2 p).2 := by
  intro k w v extra dis rebate
  rw [cpp_picks] at mp
  have g := ((station_loops run.1.1 run.2.1).mp (picks_spec.mp mp)).1
  have s : StationSafe r rs L := safe.1.1
  have m : k∈List.range (cppPrefix r.side).length := by
    rw [List.mem_range,cppPrefix_len]; exact Nat.lt_succ_of_le g.capacity
  obtain ⟨ix,_,y,e,hy⟩ := s.1.2 k m
  have wv : w=y := by simp [w,e]
  have hv : v≤50000999 := (s.2 x mx p.give g.debit p.stop g.parking p.x
    (Nat.le_min.mpr ⟨g.available,g.use⟩) p.y g.release).2.2.2.2.2.1
  have hp : w≤7994001 := wv.symm ▸ hy
  obtain ⟨a1,a2,a3,a4,a5⟩ := fee_steps (x:=p.x) (y:=p.y) (m:=p.m) hv hp g.bit
  change rebate≤extra at a1
  change extra≤4 at a2
  exact ⟨ix,by rw [wv,e],by unfold Machine; omega,by unfold Machine; omega,
    by unfold Machine; omega,a5⟩
#print axioms station_fee

end P2775Temporal.Scan.FinalIntegration.RushFrontSafe
