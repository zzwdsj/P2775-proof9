import TeachingWholeWitness
namespace TeachingOptFilter
open P2775Temporal P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open P2775Temporal.AFBridge P2775Temporal.Scan TeachingLockedCount TeachingChoiceTrace TeachingHistory TeachingRunBridge TeachingPrice TeachingBridge TeachingOnlyUnlock TeachingRoute TeachingGlobal TeachingSaturationActual TeachingWholeWitness

def Opt (T:RootedTree) (W:World) (B:Nat):Prop:=∀ n,SolvesWithin T W n→B≤n

theorem route_swap_optimal {T:RootedTree} {W:World} {B e:Nat} {d:List Nat} {y:Nat} {J:Holes}
    {P:List ParkEntry} {L:List Wire}
    (vs:T.valid W.robot) (ns:W.robot≠T.root)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (entry:NetEntry T W.robot W.holes d y J e)
    (budget:e+d.length+routePrice T y P L≤B) (opt:Opt T W B) :
    ∀ P' M,Good T y P'→Routing T y P' J M→routePrice T y P L≤routePrice T y P' M:=by
  intro P' M pk rt
  have g:NetBudget T W (e+d.length+routePrice T y P' M):=by
    refine ⟨d,y,J,e,P',travel T M,entry,pk,exact_tagged.mpr ⟨M,rt,Nat.le_refl _⟩,?_⟩
    unfold routePrice;omega
  have sop:SolvesWithin T W (e+d.length+routePrice T y P' M):=
    (net_budget_iff vs va ha _).mpr (.inr ⟨ns,g⟩)
  have q:=opt _ sop
  omega

theorem split_mem {α:Type} {x:α} {L:List α} (m:x∈L):
    ∃ pre post,L=pre++x::post:=by
  induction L with
  | nil=>simp at m
  | cons y L ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨[],L,rfl⟩
    · obtain ⟨pre,post,rfl⟩:=ih m
      exact ⟨y::pre,post,rfl⟩

theorem optimal_count_high {T:RootedTree} {y:Nat} {P:List ParkEntry} {J:Holes} {L:List Wire}
    (vy:T.valid y) (parks:Good T y P) (route:Routing T y P J L)
    (opt:∀ P' M,Good T y P'→Routing T y P' J M→routePrice T y P L≤routePrice T y P' M):
    ∀ i∈layers P,2≤liveCount T y i P L:=by
  intro i m
  obtain ⟨⟨r,z⟩,pm,eq⟩:=List.mem_map.mp m
  change r=i at eq
  subst r
  obtain ⟨pre,post,e⟩:=split_mem pm
  change P=inserted pre post i z at e
  subst P
  by_cases h:liveCount T y i (inserted pre post i z) L≤1
  · obtain ⟨M,rm,le⟩:=live_low_delete vy parks route h
    have x:=opt _ _ (deleted_parks parks) rm
    omega
  · omega

def HighStops (v:Row) : List (Layer×Pick)→Prop
  | []=>True
  | (r,p)::rs=>(p.stop=1→2≤v.l)∧HighStops (layerAfter v r p) rs
termination_by rs=>rs.length

theorem all_reads_high {T:RootedTree} {y h i:Nat} {P:List ParkEntry} {L:List Wire} {v:Row} {rs:List (Layer×Pick)}
    (read:SourceRead T y h i P L v rs)
    (high:∀ q∈layers P,2≤liveCount T y q P L):HighStops v rs:=by
  induction rs generalizing v i with
  | nil=>rw [HighStops];trivial
  | cons e rs ih=>
    obtain ⟨r,p⟩:=e
    rw [SourceRead] at read
    obtain ⟨re,idx,st,born,rest⟩:=read
    rw [HighStops]
    refine ⟨?_,ih rest⟩
    intro stop
    have h':=high _ (st.mp stop)
    omega

-- The genuine optimal whole board now has a complete teaching-row
-- trace requiring no low-lock ordinary parking. This is a whole
-- SolvesWithin theorem, not an assumed optimal prefix.
theorem global_ordinary_only_unlock {T:RootedTree} {W:World} {B:Nat}
    (vs:T.valid W.robot) (ns:W.robot≠T.root)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (sol:SolvesWithin T W B) (opt:Opt T W B):
    ∃ t p rs f,ArithmeticOffer T W.robot W.holes t p∧
      ChoiceGreedy (initial t) rs f∧rs.map Prod.fst=Scan.rows T W.robot W.holes∧
      HighStops (exactSeed t p) rs∧(p:Int)+f+T.dep W.robot≤B:=by
  have hist:=((history_budget_iff vs va ha).mp sol).resolve_left ns |>.2
  obtain ⟨t,p,d,y,J,e,h,P,L,rs,f,off,entry,axis,pk,route,bound,g,rows,read,le⟩:=hist
  have sw:=route_swap_optimal vs ns va ha entry bound opt
  have high:=optimal_count_high axis.vy pk route sw
  exact ⟨t,p,rs,f,off,g,rows,all_reads_high read high,le⟩

theorem global_corridor_sources {T:RootedTree} {W:World} {B e y a b:Nat} {d:List Nat} {J:Holes}
    {P:List ParkEntry} {L:List Wire} {v:Row}
    (vs:T.valid W.robot) (ns:W.robot≠T.root)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (entry:NetEntry T W.robot W.holes d y J e)
    (vy:T.valid y) (parks:Good T y P) (g:Routing T y P J L)
    (bound:e+d.length+routePrice T y P L≤B) (opt:Opt T W B)
    (read:v.l=liveCount T y (a+1) P L) (pos:0<v.l)
    (apos:0<a) (bn:b≤T.dep y) (corr:∀ q∈layers P,a<q→b≤q):
    ∀ i,a≤i→i<b→(true,ascent T y i)∈L.map Prod.fst:=by
  have sw:=route_swap_optimal vs ns va ha entry bound opt
  obtain ⟨⟨⟨tag,x⟩,w⟩,em,live⟩:=TeachingPhysicalRow.live_count_witness
      (T:=T) (y:=y) (i:=a+1) (P:=P) (L:=L) (by omega)
  have te:tag=true:=live.1
  subst tag
  have early:level T y x≤a:=by have q:=live.2.1;change level T y x<a+1 at q;omega
  have lock:∀ q∈layers P,level T y x<q→b≤q:=by
    intro q qm xq
    by_cases h:a<q
    · exact corr q qm h
    · exact False.elim (live.2.2 ⟨q,qm,xq,by omega⟩)
  exact physical_saturation vy parks g (sw P · parks ·) em apos bn early lock

#print axioms route_swap_optimal
#print axioms optimal_count_high
#print axioms global_ordinary_only_unlock
#print axioms global_corridor_sources
end TeachingOptFilter
