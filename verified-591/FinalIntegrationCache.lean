import FinalIntegrationKeys
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

variable {n K H i B : Nat} {cs rs : List Layer} {L : Calls}

def mirror (C : Cache) : FriendCache := fun k =>
  match C k with
  | none => -1
  | some w => w

theorem lookup (pos : 0<i) (o : Consecutive i cs) (on : Bool) (C : Cache)
    (x : Request) (q : QueryOK n cs x) :
    let old := if on then mirror C (slot n cs x) else -1
    (old<0 ↔ ¬(on && (C (slot n cs x)).isSome)=true) ∧
    cppRead on i n cs x (mirror C)=
      (↑(fetch on n cs C x).1,mirror (fetch on n cs C x).2) := by
  have w := (cpp_walk pos o q.2).1
  cases on with
  | false => simp [cppRead,fetch,w,recompute]
  | true =>
    cases e : C (slot n cs x) with
    | some v => simp [cppRead,fetch,mirror,e]; intro h; omega
    | none =>
      simp [cppRead,fetch,mirror,e,w,recompute]
      funext k
      unfold mirror
      by_cases h : k=slot n cs x <;> simp [h]
#print axioms lookup

def gatePass (a : ForwardTables) (i B : Nat) (cs : List Layer) (e : CppEvent) :=
  let j := i+cs.length-1
  (yAt i (a.count targets (j+1)) (a.count holes (j+1)) cs e).takeWhile
    (fun x => (gate a j B x).2)

theorem y_pass (f : CppAt n K H i (cs++rs) L) (u : Located a n i (cs++rs))
    (ne : cs≠[]) (pl : ∀ r∈cs, Plain r) (B : Nat)
    (e : CppEvent) (mem : e∈(cppBatch i n cs L).1) :
    gatePass a i B cs e=cppY i B cs rs e := by
  have loc : Located a n (i+cs.length-1+1) rs := by
    have := f.pos
    rw [show i+cs.length-1+1=i+cs.length by omega]
    exact u.next
  simp only [gatePass,gate_val,loc.counts,← y_at i B cs rs e]
  have aux (xs : Calls) (ok : ∀ x∈xs, atGuard a (i+cs.length-1) B x=cppGuard B rs x) :
      xs.takeWhile (atGuard a (i+cs.length-1) B)=xs.takeWhile (cppGuard B rs) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.takeWhile_cons,List.takeWhile_cons,ok x (.head _),ih (fun y m => ok y (.tail _ m))]
  apply aux
  intro x m
  rw [y_all] at m
  exact loc.guard B x (f.columns (f.chain_tested ne pl x (List.mem_flatMap.mpr ⟨e,mem,m⟩)).2)
#print axioms y_pass

-- One final y-test is prepaid also on supply failure, when ys is never called.
def observedRequests (a : ForwardTables) (on : Bool) (i n B : Nat) (cs : List Layer) :
    FriendCache → List Request → Nat
  | _,[] => 0
  | c,x::xs =>
    let z := cppRead on i n cs x c
    let old := if on then c (slot n cs x) else -1
    4+(if old<0 then (cppSteps i cs x.1.1 x.2).length else 0)+
      2*((gatePass a i B cs (x,z.1)).length+1)+observedRequests a on i n B cs z.2 xs

theorem request_eq (pos : 0<i) (o : Consecutive i cs) (bud : B≤infCost)
    (on : Bool) (C : Cache) (xs : List Request) (ok : ∀ x∈xs, QueryOK n cs x)
    (agree : ∀ e∈(cppEvents on i n cs (mirror C) xs).1,
      gatePass a i B cs e=cppY i B cs rs e) :
    observedRequests a on i n B cs (mirror C) xs=requestFee on n B cs rs C xs := by
  induction xs generalizing C with
  | nil => rfl
  | cons x xs ih =>
    have q := ok x (.head _)
    obtain ⟨miss,read⟩ := lookup pos o on C x q
    simp only [cppEvents,read] at agree
    have sub := ih _ (fun y m => ok y (.tail _ m)) (fun e m => agree e (.tail _ m))
    have out := cpp_y_saved (rs:=rs) pos o x q.2 (fetch on n cs C x).1 bud
    rw [← y_at,cpp_saved_break] at out
    have len := congrArg List.length out
    rw [List.length_map,y_at] at len
    rw [observedRequests,requestFee,read]
    simp only [agree _ (.head _),len,sub,(cpp_walk pos o q.2).2.1]
    by_cases h : (on && (C (slot n cs x)).isSome)=true
    · rw [if_neg (fun t => miss.mp t h),if_pos h]
    · rw [if_pos (miss.mpr h),if_neg h]
#print axioms request_eq

theorem batch_requests (f : CppAt n K H i (cs++rs) L) (u : Located a n i (cs++rs))
    (ne : cs≠[]) (pl : ∀ r∈cs, Plain r) (bud : B≤infCost) :
    let on := decide (8≤cs.length ∧ 64≤L.length)
    observedRequests a on i n B cs (fun _ => -1) (cppQueries i cs L)=
      requestFee on n B cs rs cold (requests cs L) := by
  intro on
  have o := cpp_order_left f.order
  rw [← cpp_queries o]
  apply request_eq (a:=a) f.pos o bud on cold
  · rw [cpp_queries o]
    exact fun x m => (requests_ok (f.frame.flow f.tk f.hh) x m).1
  · exact y_pass f u ne pl B
#print axioms batch_requests
end P2775Temporal.Scan.FinalIntegration
