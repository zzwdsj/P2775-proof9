import CacheLoop
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Trace

variable {n B : Nat} {cs rs : List Layer} {L : Calls}

def cachedCalls (n : Nat) (L : Calls) (B : Nat) (cs rs : List Layer) :=
  cacheLoop (decide (8≤cs.length ∧ 64≤L.length)) n B cs rs cold (requests cs L)

def FlowBound (n : Nat) (L : Calls) :=
  ∀ x∈L, -(n:Int)≤x.1.b ∧ x.1.b≤(n:Int)

theorem requests_ok (h : FlowBound n L) (x : Request) (m : x∈requests cs L) :
    QueryOK n cs x ∧ slot n cs x<3*(cs.length+1)*(2*n+1) := by
  obtain ⟨z,mz,m⟩ := List.mem_flatMap.mp m
  obtain ⟨f,mf,rfl⟩ := List.mem_map.mp m
  have ok : QueryOK n cs (z,f) := ⟨h z mz,(modes_list z.1 cs f).mp mf⟩
  exact ⟨ok,query_bound ok⟩
#print axioms requests_ok

theorem cached_calls (h : FlowBound n L) (plain : ∀ r∈cs, Plain r) (ne : cs≠[]) :
    cachedCalls n L B cs rs=chainCalls L B cs rs := by
  rw [cachedCalls,cache_loop _ cold_ok _ (fun x m => (requests_ok h x m).1)]
  rw [requests,List.flatMap_assoc,chainCalls]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨t,c⟩ _
  dsimp only
  rw [List.flatMap_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro f m
  exact emitY_eq plain ne ((t,c),f) ((modes_list t cs f).mp m)
#print axioms cached_calls
end Scan
end P2775Temporal
