import CorridorCppWalk
import FriendCache
import FrameRun
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {i n K H : Nat} {cs rs : List Layer} {L : Calls}

def cppQueries (i : Nat) (cs : List Layer) (L : Calls) : List Request :=
  L.flatMap fun v => (cppGives i cs v.1).map (Prod.mk v)

theorem cpp_queries (o : Consecutive i cs) (L : Calls) :
    cppQueries i cs L=requests cs L := by
  simp only [cppQueries,cpp_gives o,requests]
#print axioms cpp_queries

def cppRead (on : Bool) (i n : Nat) (cs : List Layer) (x : Request) (C : FriendCache) :
    Int × FriendCache :=
  let j := slot n cs x
  let w := if on then C j else -1
  if w<0 then
    let v := (cppWalk i cs x.1.1 x.2).2
    (v,if on then fun k => if k=j then v else C k else C)
  else (w,C)

def CppRange (i n : Nat) (cs : List Layer) (x : Request) :=
  QueryOK n cs x ∧ slot n cs x<3*(cs.length+1)*(2*n+1) ∧
  CppWalkRange i cs x.1.1 x.2 ∧ recompute cs x≤1996002

theorem cpp_read (pos : 0<i) (o : Consecutive i cs) (hi : n<1000) (le : cs.length≤n)
    {x : Request} (q : QueryOK n cs x) (on : Bool) {C : FriendCache} (ok : cacheOK n cs C) :
    let z := cppRead on i n cs x C
    CppRange i n cs x ∧ z.1=↑(recompute cs x) ∧ cacheOK n cs z.2 := by
  have w := (cpp_walk pos o q.2).1
  obtain ⟨walk,_,lim⟩ := cpp_walk_range pos o q.2 hi le q.1
  rw [w] at lim
  have e : cppRead on i n cs x C=cacheRead n cs x.1.1 x.2 on C := by
    cases on
    · simp [cppRead,cacheRead,w]
    · simp [cppRead,cacheRead,slot,w]
  obtain ⟨idx,val,st⟩ := cache_step ok q.1 q.2 on
  dsimp only
  rw [e]
  exact ⟨⟨q,idx,walk,by unfold recompute; omega⟩,val,st⟩
#print axioms cpp_read

-- Each event has the request and the w seen after either branch of the cache.
abbrev CppEvent := Request × Int

def cppEvents (on : Bool) (i n : Nat) (cs : List Layer) :
    FriendCache → List Request → List CppEvent × FriendCache
  | C,[] => ([],C)
  | C,x::xs =>
    let z := cppRead on i n cs x C
    let r := cppEvents on i n cs z.2 xs
    ((x,z.1)::r.1,r.2)

theorem cpp_events (pos : 0<i) (o : Consecutive i cs) (hi : n<1000) (le : cs.length≤n)
    (on : Bool) {C : FriendCache} (ok : cacheOK n cs C)
    (xs : List Request) (hx : ∀ x∈xs, QueryOK n cs x) :
    let r := cppEvents on i n cs C xs
    r.1=xs.map (fun x => (x,(recompute cs x:Int))) ∧ cacheOK n cs r.2 ∧
    ∀ x∈xs, CppRange i n cs x := by
  induction xs generalizing C with
  | nil => exact ⟨rfl,ok,by simp⟩
  | cons x xs ih =>
    obtain ⟨range,w,inv⟩ := cpp_read pos o hi le (hx x (.head _)) on ok
    obtain ⟨tail,fin,rest⟩ := ih inv (fun y m => hx y (.tail _ m))
    simp only [cppEvents,List.map_cons,w,tail]
    exact ⟨trivial,fin,by simpa using And.intro range rest⟩
#print axioms cpp_events

def cppBatch (i n : Nat) (cs : List Layer) (L : Calls) :=
  cppEvents (decide (8≤cs.length ∧ 64≤L.length)) i n cs (fun _ => -1) (cppQueries i cs L)

theorem cpp_batch (pos : 0<i) (o : Consecutive i cs) (hi : n<1000) (le : cs.length≤n)
    (h : FlowBound n L) :
    (cppBatch i n cs L).1=(requests cs L).map (fun x => (x,(recompute cs x:Int))) ∧
    cacheOK n cs (cppBatch i n cs L).2 ∧
    ∀ x∈cppQueries i cs L, CppRange i n cs x := by
  unfold cppBatch
  rw [cpp_queries o]
  exact cpp_events pos o hi le _ (cache_empty n cs) _ (fun _ m => (requests_ok h _ m).1)
#print axioms cpp_batch

theorem FrameOK.cpp_ranges (h : FrameOK n K H (cs++rs) L) (tk : K<n) (hh : H<n)
    (hi : n<1000) (pos : 0<i) (o : Consecutive i cs) (le : cs.length≤n) :
    ∀ e∈(cppBatch i n cs L).1, CppRange i n cs e.1 ∧ 0≤e.2 ∧ e.2≤1996002 := by
  obtain ⟨events,_,range⟩ := cpp_batch pos o hi le (h.flow tk hh)
  rw [events]
  intro e m
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  rw [cpp_queries o] at range
  have a := range x hx
  have b := a.2.2.2
  exact ⟨a,by dsimp only; omega⟩
#print axioms FrameOK.cpp_ranges
end Scan
end P2775Temporal
