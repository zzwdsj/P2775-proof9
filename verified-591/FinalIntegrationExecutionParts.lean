import FinalIntegrationTrimReads
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

variable {n K H i B : Nat} {rs : List Layer} {L : Calls}

theorem part_covers (q : LoopPlan rs) (loc : Located a n i rs) (pos : 0<i)
    (small : n<1000) (tk : K≤999) (hh : H≤999) (p : Trials) :
    ∀ v∈pieces a n i p q L B, checked a n K H v →
      SaveCover a n K H v ∧ TrimCover a n K H v := by
  induction q generalizing i L B p with
  | last =>
    rw [pieces]
    split <;> intro v m _ <;> obtain rfl := List.mem_singleton.mp m <;> exact ⟨trivial,trivial⟩
  | @station r tail g bit t ih =>
    rw [pieces]
    split
    · intro v m _; obtain rfl := List.mem_singleton.mp m; exact ⟨trivial,trivial⟩
    have next : Located a n (i+1) tail := Located.next (cs:=[r]) (rs:=tail) loc
    intro v m ok
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨station_saves next tk hh ok,trivial⟩
    · exact ih next (by omega) p _ m ok
  | @chain cs tail ne pl edge t ih =>
    rw [pieces]
    split
    · intro v m _; obtain rfl := List.mem_singleton.mp m; exact ⟨trivial,trivial⟩
    intro v m ok
    rcases List.mem_cons.mp m with rfl|m
    · have u : Located a n (i+cs.length-1+1) tail := by
        rw [show i+cs.length-1+1=i+cs.length by omega]
        exact loc.next
      exact ⟨corridor_saves u tk hh ok,corridor_trim u small ok⟩
    · split at m <;> exact ih loc.next (by omega) _ _ m ok
#print axioms part_covers

def AllParts (j : Job T W) (a : ForwardTables) :=
  let n := T.vertices.length
  let K := a.count targets 1
  let H := a.count holes 1
  ∀ d∈order j a zeroed, ∀ v∈segments j a d,
    SaveCover a n K H v ∧ TrimCover a n K H v ∧ LocalSpace j (locals n v) ∧
    ∃ left right : Log, bodyLog j a zeroed d=left++expand a zeroed n K H v++right

theorem all_parts (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    AllParts j a := by
  unfold AllParts
  intro n K H d md v mv
  rw [order,(driver_cut j u zeroed).2] at md
  have data := pass_projection j u zeroed md
  obtain ⟨ok,space⟩ := data.2.2.2.2 v mv
  have small := j.hi
  have totals := capacity_totals j.vs j.va
  have tk : K≤999 := by rw [show K=_ from u.counts targets]; omega
  have hh : H≤999 := by rw [show H=_ from u.counts holes]; omega
  have h := part_covers (treePlan j.va j.vs j.ns) u (by decide) small tk hh d.1 v mv ok
  refine ⟨h.1,h.2,space,?_⟩
  obtain ⟨l,r,eq⟩ := List.append_of_mem mv
  rw [data.1,eq,List.flatMap_append,List.flatMap_cons]
  have mid (p q x s t : Log) : ∃ left right : Log,
      p++(q++(x++s))++t=left++x++right := ⟨p++q,s++t,by simp⟩
  exact mid _ _ _ _ _
#print axioms all_parts

def BoundComparisons (j : Job T W) (a : ForwardTables) (refs : Nat → References j) :=
  ∀ k, let path := bindPath j a (refs k)
       KeptPath j path ∧ executedKeys j a (refs k)+unusedKeys j a (refs k)=keyTotal j path ∧
       ∀ p q z b, traceKeys j a=p++.emplace z b::q →
         path z=operandsAt j p z (refs k p z).val ∧
         (b=true ↔ ∀ y∈liveNodes p z, j.adj.signature W.holes (tip y)≠j.adj.signature W.holes (tip z)) ∧
         (∀ x∈path z, ∃ y∈p.filterMap (selected false), invocation y=invocation z ∧
           x=seedVectors j y ∧ (x.bit,x.yo,x.yf)=j.adj.signature W.holes (tip y)) ∧
         ∀ d, (order j a zeroed)[k]?=some d →
           let M := min ((j.adj.sideDepths W.holes W.robot).length+1+2) (a.count targets 1)+1
           let before := (issue M (codeBefore j a d.2 M p z) (fun _ => infCost)).1
           ∃ head tail : Log, head.length=4 ∧
             bodyLog j a zeroed d=head++before++keyOp j z b::tail

theorem bound_comparisons (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (refs : Nat → References j) : BoundComparisons j a refs := by
  intro k path
  refine ⟨bound_path j a (refs k),key_debit j u _,?_⟩
  intro p q z b cut
  have h := call_bound j u (refs k) cut
  refine ⟨h.1,insertion_result j cut,h.2.1,?_⟩
  intro d md M before
  obtain ⟨head,tail,len,eq⟩ := entry_key j u d.2 cut
  unfold bodyLog
  dsimp only
  rw [eq]
  simp only [List.append_assoc,List.cons_append]
  exact ⟨head,_,len,rfl⟩
#print axioms bound_comparisons

end P2775Temporal.Scan.FinalIntegration
