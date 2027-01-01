import TeachingCutCount
namespace TeachingHistory
open P2775Temporal P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open P2775Temporal.AFBridge P2775Temporal.Scan TeachingLockedCount TeachingPlanKeys TeachingReplayKeys TeachingChoiceTrace TeachingCutCount TeachingPrice TeachingBridge TeachingExactRow TeachingPhysicalRow TeachingRunBridge

theorem signature_row {T:RootedTree} {s:Nat} {Q:List ParkEntry} {u k:List Nat} {R:PairList Nat}
    {rs:List (Layer×Pick)} {r:Layer} {p:Pick}
    (ss:(keys rs).map sig=(timeline T s Q (src R) (u++(k++dst R))).map pulseSig)
    (m:(r,p)∈rs):
    0<r.idx∧(p.stop=1↔r.idx∈layers Q)∧p.y=(binAt T s (src R) r.idx).length:=by
  have x:sig (TeachingReplayKeys.key r p)∈(keys rs).map sig:=
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨(r,p),m,rfl⟩,rfl⟩
  rw [ss] at x
  obtain ⟨q,qm,e⟩:=List.mem_map.mp x
  obtain ⟨pos,cap,qe⟩:=time_mem.mp qm
  have a:q.idx=r.idx:=congrArg Prod.fst e
  have b:q.stop=p.stop:=congrArg (fun t:Nat×Nat×Nat=>t.2.1) e
  have c:q.emit.length=p.y:=congrArg (fun t:Nat×Nat×Nat=>t.2.2) e
  rw [qe] at b c
  change stopAt Q q.idx=p.stop at b
  change (binAt T s (src R) q.idx).length=p.y at c
  rw [a] at pos b c
  refine ⟨pos,?_,c.symm⟩
  rw [←b]
  unfold stopAt
  by_cases m:r.idx∈layers Q <;> simp [m]

def Chronology (rs:List (Layer×Pick)) (i:Nat):Prop:=
  rs.map (fun e=>e.1.idx)=List.range' i rs.length

def SourceRead (T:RootedTree) (y h i:Nat) (P:List ParkEntry) (L:List Wire) (v:Row):
    List (Layer×Pick)→Prop
  | [] => v.l=liveCount T y (h+i) P L
  | (r,p)::rs => v.l=liveCount T y (h+i) P L∧
      r.idx=i∧(p.stop=1↔h+i∈layers P)∧p.y=bornCount T y (h+i) L∧
      SourceRead T y h (i+1) P L (layerAfter v r p) rs
termination_by rs=>rs.length

theorem chronology_cons {r:Layer} {p:Pick} {rs:List (Layer×Pick)} {i:Nat}:
    Chronology ((r,p)::rs) i↔r.idx=i∧Chronology rs (i+1):=by
  simp [Chronology,List.range'_succ]

theorem greedy_history {T:RootedTree} {y h i:Nat} {P:List ParkEntry} {L:List Wire}
    {t:State} {rs:List (Layer×Pick)} {f:Int} {v:Row}
    (g:ChoiceGreedy t rs f) (eq:asState v=t)
    (order:Chronology rs i)
    (align:∀ q∈rs,(q.2.stop=1↔h+q.1.idx∈layers P)∧q.2.y=bornCount T y (h+q.1.idx) L)
    (read:v.l=liveCount T y (h+i) P L):
    SourceRead T y h i P L v rs:=by
  induction g generalizing i v with
  | nil=>rw [SourceRead];exact read
  | @cons t r p rs n leg tail ih=>
    have ⟨idx,ord⟩:=chronology_cons.mp order
    have ⟨stop,born⟩:=align (r,p) (by simp)
    simp only [idx] at stop born
    have l:LegalAF r (asState v) p (greedy r (asState v) p):=by rwa [eq]
    have e:asState (layerAfter v r p)=AFBridge.out r t p (greedy r t p):=by
      rw [layer_state_exact v r p l,eq]
    have read':(layerAfter v r p).l=liveCount T y (h+(i+1)) P L:=by
      have x:=row_reads_lock l read stop born
      simpa only [Nat.add_assoc] using x
    rw [SourceRead]
    exact ⟨read,idx,stop,born,ih e ord (fun q m=>align q (by simp [m])) read'⟩

theorem init_l (t:EntryState) (p:Nat):(exactSeed t p).l=t.l:=by
  unfold exactSeed initial
  cases hn:t.need <;> simp [hn,norm,probeSeed]

-- A genuine physical cut decomposition, plus exact old FrontPlan
-- receipt construction, delivers actual selected source counts at
-- every stage of the new row recurrence. This does not require that
-- the normalized greedy x values match the old physical payments.
theorem physical_plan_history {T:RootedTree} {y s h d p:Nat} {A H E:Holes} {t:EntryState}
    {P Q:List ParkEntry} {R U K I F:List Wire}
    (div:Divide T y s h P Q)
    (g:Both T y s h P Q H E R U K I F)
    (agree:∀ x,0<level T s x→H x=E x)
    (va:ValidHoles T.cutTree A) (off:ArithmeticOffer T s A t p)
    (neg:t.b≤0) (debit:RealDebit T s A t.need E d)
    (sel:Selected T s Q E F (I.map Prod.fst))
    (ha:U.length=t.a) (hl:K.length=t.l) (hc:I.length=t.b.natAbs):
    ∃ rs f,ChoiceGreedy (initial t) rs f∧rs.map Prod.fst=Scan.rows T s A∧
      SourceRead T y h 1 (joinStops h P Q) (laid R U K I F) (exactSeed t p) rs∧
      f≤(d:Int)+2*Q.length+frontPrice T s F (U.map Prod.snd) (K.map Prod.snd) (I.map Prod.fst):=by
  obtain ⟨rs,f,R',raw,pm,g',eq,ss,le⟩:=front_plan_key_run div.vs div.ne va off neg debit div.front g.2 sel
    (by simpa) (by simpa) (by simpa)
  have order:Chronology rs 1:=by
    unfold Chronology
    have x:=congrArg (List.map Layer.idx) eq
    rw [List.map_map] at x
    change rs.map (fun e=>e.1.idx)=(Scan.rows T s A).map Layer.idx at x
    rw [x]
    have l:=congrArg List.length eq
    simp only [List.length_map,TeachingEntryBridge.rows_length_exact] at l
    rw [l]
    simp [Scan.rows,Scan.row,List.map_map,Function.comp_def]
  have align:∀ q∈rs,(q.2.stop=1↔h+q.1.idx∈layers (joinStops h P Q))∧
      q.2.y=bornCount T y (h+q.1.idx) (laid R U K I F):=by
    intro q qm
    obtain ⟨r,p⟩:=q
    obtain ⟨pos,stop,born⟩:=signature_row ss qm
    exact ⟨stop.trans (stop_cut div pos).symm,born.trans ((birth_cut_exact div g pos).trans (born_front_bin pm)).symm⟩
  have read:(exactSeed t p).l=liveCount T y (h+1) (joinStops h P Q) (laid R U K I F):=by
    rw [init_l,locked_cut_exact div g agree,hl]
  exact ⟨rs,f,g',eq,greedy_history g' (exactSeed_state t p) order align read,le⟩

#print axioms signature_row
#print axioms greedy_history
#print axioms physical_plan_history
end TeachingHistory
