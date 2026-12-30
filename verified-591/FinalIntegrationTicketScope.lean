import FinalIntegrationIssueScope
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def paymentActs (j : Job T W) (B : Nat) (x : Ticket) (r z : Pay) :=
  let v := actualBins j x
  let q := observedGrid j x r z
  if (firstGuard j x r z).2 then
    if (fitsTest v r z).2 then
      if q.price+q.c>B then [] else gridActs (route v (x.2.h-1) r z)
    else []
  else []

def pairTape (j : Job T W) (B : Nat) (x : Ticket) :=
  payments.flatMap fun r => payments.flatMap (paymentActs j B x r)

def ticketTape (j : Job T W) (B : Nat) (x : Ticket) :=
  if x.1>B then [] else forkActs (atTicket j x) (x.2.m-1) x.2.g (pairTape j B x)

theorem scope_many {α : Type} (K : Nat) (s : Heap) (f : α → List Act) (l : List α)
    (b : used s≤K) (h : ∀ x∈l, Scope K s (f x) s) : Scope K s (l.flatMap f) s := by
  induction l with
  | nil => exact .nil b
  | cons x l ih => exact (h x (.head _)).join (ih fun y m => h y (.tail _ m))
#print axioms scope_many

theorem dominant_site (j : Job T W) (a : ForwardTables) (l : List Site)
    (ok : ∀ x∈l, here j a x) :
    ∃ s, here j a s ∧ ∀ x∈l, localCells j a x≤localCells j a s := by
  induction l with
  | nil => exact ⟨.idle,trivial,by simp⟩
  | cons x l ih =>
    obtain ⟨s,h,g⟩ := ih fun y m => ok y (.tail _ m)
    by_cases e : localCells j a x≤localCells j a s
    · exact ⟨s,h,by simp [e]; exact g⟩
    · refine ⟨x,ok _ (.head _),fun y m => ?_⟩
      rcases List.mem_cons.mp m with rfl|m
      · exact Nat.le_refl _
      · exact Nat.le_trans (g y m) (Nat.le_of_not_ge e)
#print axioms dominant_site

def branchSpace (n : Nat) := 3*(2+8*n+2*(n+1))

-- The margin on the left remains available for other, inner and peer,
-- including sorting. The set is accounted separately in resident.
theorem ticket_scope (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) {x : Ticket} (m : x∈tickets j) (paid : x.1≤B) :
    let b := atTicket j x
    let i := x.2.m-1
    let g := x.2.g
    ∃ site K, here j a site ∧ branchSpace T.vertices.length+K≤localCells j a site ∧
      Scope K [] (ticketTape j B x) [] ∧
      amount (ticketTape j B x)+10=ticketCharge j B x+amount (pairTape j B x) ∧
      (both b x.2.m g x.1).2.2.2.length=i+1 ∧ (both b x.2.m g x.1).2.2.1.length=g ∧
      AdjustedOK b x := by
  intro b i g
  let n := T.vertices.length
  let sites := Site.fork::payments.flatMap fun r => payments.map fun z => Site.pair x r z
  have ok : ∀ s∈sites, here j a s := by
    intro s h
    rcases List.mem_cons.mp h with rfl|h
    · trivial
    obtain ⟨r,_,p⟩ := List.mem_flatMap.mp h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp p
    rw [here,(visits_eq j u).2.1]
    exact m
  obtain ⟨site,hs,le⟩ := dominant_site j a sites ok
  let K := localCells j a site-branchSpace n
  have base : forkSpace n≤localCells j a site := le .fork (.head _)
  have sum : branchSpace n+(4*(i+1)+4*g+(i+1)+(g+1))≤forkSpace n := by
    have h : 4*(i+1)+4*g+(i+1)+(g+1)≤4*(n+1)+4*n+2*(n+1) := adjust_space j x m
    change branchSpace n+_≤branchSpace n+4*(n+1)+4*n+2*(n+1)
    omega
  have lim : used []+4*(i+1)+4*g+(i+1)+(g+1)≤K := by
    change 0+_+_+_+_≤_
    unfold K; omega
  let t := forkHeap b i g []
  have h := transfer_pair b i g [] K lim
  have size : used t≤0+4*(i+1)+4*g := h.1
  have r : Scope K t (pairTape j B x) t := by
    apply scope_many _ _ _ _ (by omega)
    intro p mp
    apply scope_many _ _ _ _ (by omega)
    intro z mz
    have d : forkSpace n+gridSpace (observedGrid j x p z).ready.length
        (observedGrid j x p z).locked.length≤localCells j a site :=
      le (.pair x p z) (.tail _ (List.mem_flatMap.mpr ⟨p,mp,List.mem_map.mpr ⟨z,mz,rfl⟩⟩))
    unfold paymentActs
    dsimp only
    split
    · split
      · split
        · exact .nil (by omega)
        · apply (grid_scope _ _ _ _).1
          unfold observedGrid at d
          dsimp only at d
          unfold K; omega
      · exact .nil (by omega)
    · exact .nil (by omega)
  have fit := (native_adjust j x m).2.2
  have y := (adjust_reads _ _ _ fit.1).2.2
  have v := (adjust_reads _ _ _ fit.2.1).2.2
  obtain ⟨run,eq⟩ := h.2 (pairTape j B x) r
  rw [ticketTape,if_neg (Nat.not_lt.mpr paid)]
  refine ⟨site,K,hs,by change branchSpace n+K≤_; unfold K; omega,run,?_,?_,?_,fit⟩
  · rw [eq]
    simp only [ticketCharge,if_neg (Nat.not_lt.mpr paid),adjust_val,y,
      move_eq _ _ _ 1 fit.1,move_eq _ _ _ 0 fit.2.1,debit,b,i,g]
    omega
  · simp only [both,adjust_val,List.length_cons,List.length_map,b,y,i]
  · simp only [both,adjust_val,b,g,v]
#print axioms ticket_scope

def ForkCuts (j : Job T W) (a : ForwardTables) (d : StageData) :=
  let M := entryWidth j a
  let c := sections j a M d.2
  c.flatMap launched=(tickets j).filter (fun x => decide (x.1≤d.2)) ∧
  ∀ p q f x, c=p++.call f x::q →
    let start := issue M (p.flatMap (eraseSection j a M d.2)) (fun _ => infCost)
    let pay := payPairs j.adj W.robot W.holes a M d.2 f x
    (∃ h t : Log, h.length=4 ∧ bodyLog j a zeroed d=
      h++start.1++(issue M pay start.2).1++t) ∧
    AdjustedOK (atTicket j x) x ∧
    amount (ticketTape j d.2 x)+10=ticketCharge j d.2 x+amount (pairTape j d.2 x) ∧
    ∃ site K, here j a site ∧ branchSpace T.vertices.length+K≤localCells j a site ∧
      ∀ l r, ticketTape j d.2 x=l++r → ∃ m, Scope K [] l m ∧ used m≤K ∧ Scope K m r []

theorem fork_scope_steps (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (d : StageData) : ForkCuts j a d := by
  refine ⟨(section_order j u d.2).1,?_⟩
  intro p q f x eq start pay
  obtain ⟨m,b,h,t,w,e⟩ := section_cut j u d.2 p q f x eq
  obtain ⟨s,K,hs,c,r,fee,_,_,ok⟩ := ticket_scope j u d.2 m b
  refine ⟨?_,ok,fee,s,K,hs,c,r.cut⟩
  unfold bodyLog
  dsimp only
  rw [e]
  simp only [List.append_assoc]
  exact ⟨h,_,w,rfl⟩
#print axioms fork_scope_steps

end P2775Temporal.Scan.FinalIntegration
