import FinalIntegrationDeep
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Walk every original adjacency slot, including the excluded parent.
def skipParent (p : Nat) : List Nat → List (Nat × Bool)
  | [] => []
  | x::xs => (x,decide (x≠p))::skipParent p xs

def rawKids (G : Adj T) (u : Nat) :=
  (skipParent (T.par u) (G.g u)).filterMap fun x => if x.2 then some x.1 else none

theorem original_order (G : Adj T) (u : Nat) :
    (skipParent (T.par u) (G.g u)).map Prod.fst=G.g u ∧ rawKids G u=G.kids u := by
  unfold rawKids Adj.kids
  induction G.g u with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    by_cases e : x=T.par u <;> simp [skipParent,List.filter_cons,e,ih]
#print axioms original_order

def endpoint (G : Adj T) (s v : Nat) := G.cppLocate (T.vertices.length+1-T.dep v) [] s v

theorem deep_order (j : Job T W) {v : Nat} (m : v∈j.adj.kids W.robot) :
    let z := endpoint j.adj W.robot v
    Follow j.adj W.robot v z.path z.node z.ys ∧ (z.path++[z.node]).length≤999 ∧
    (z.path++[z.node]).head?=some v ∧
    z.ys=(if 3≤(j.adj.g z.node).length then rawKids j.adj z.node else []) ∧
    (chainOps j.adj.g W.holes (decide (3≤(j.adj.g z.node).length)) W.robot ⟨0,0,0⟩
      (z.path++[z.node])).filterMap hAccess=
      z.path++(if 3≤(j.adj.g z.node).length then [z.node] else []) := by
  obtain ⟨vv,nv,pv⟩ := (j.adj.kid j.vs j.ns).mp m
  have dep := T.depth_step _ vv nv
  have hi := j.hi
  obtain ⟨xs,eq,h,le⟩ := raw_follow j.adj (k:=T.vertices.length+1-T.dep v) vv nv pv (by omega) []
  rw [List.nil_append] at eq
  subst xs
  obtain ⟨head,_,_,_,e,r⟩ := h.observed W.holes ⟨0,0,0⟩
  exact ⟨h,Nat.le_trans le (by omega),head,by rw [(original_order ..).2]; exact e,r⟩
#print axioms deep_order

def deepName (G : Adj T) (s v : Nat) : Invocation :=
  .deep (endpoint G s v).path (endpoint G s v).node

def shallowCalls (j : Job T W) (a : ForwardTables) : List Invocation :=
  if 3≤(j.adj.g W.robot).length then
    .child::(if T.par W.robot≠T.root ∧
      (W.holes (T.par W.robot) || decide (0<a.count holes 1))=true then [.probe] else [])
  else []

def invocations (j : Job T W) (a : ForwardTables) :=
  shallowCalls j a ++ ((rawKids j.adj W.robot).filter fun v =>
    decide (3≤(j.adj.g (endpoint j.adj W.robot v).node).length)).map (deepName j.adj W.robot)

def attach : Invocation → Nat → Seed
  | .child => Seed.child
  | .probe => Seed.probe
  | .deep l u => Seed.deep l u

def ysFor (j : Job T W) (i : Invocation) :=
  (rawKids j.adj (i.center W.robot)).map (attach i)

theorem unique_scopes (j : Job T W) : (invocations j a).Nodup := by
  let G := j.adj
  let s := W.robot
  have aux (l : List Nat) (nd : l.Nodup) (sub : ∀ v∈l,v∈G.kids s) :
      (l.map (deepName G s)).Nodup := by
    induction l with
    | nil => exact .nil
    | cons x xs ih =>
      obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih nd (fun v m => sub v (.tail _ m))⟩
      intro h
      obtain ⟨v,m,eq⟩ := List.mem_map.mp h
      have head := (deep_order j (sub v (.tail _ m))).2.2.1
      have other := (deep_order j (sub x (.head _))).2.2.1
      obtain ⟨p,n⟩ := Invocation.deep.inj eq
      unfold G s at p n
      rw [p,n,other] at head
      exact ne ((Option.some.inj head).symm ▸ m)
  rw [invocations,(original_order ..).2]
  generalize e : (List.filter _ (j.adj.kids W.robot))=l
  have hd := aux l (by rw [← e]; exact List.filter_sublist.nodup (j.adj.child_list j.vs).nd)
    (by rw [← e]; exact fun v m => (List.mem_filter.mp m).1)
  unfold shallowCalls
  split
  · split <;> simp [deepName] at hd ⊢ <;> exact hd
  · exact hd
#print axioms unique_scopes

theorem invocation_order (j : Job T W) :
    (invocations j a).Nodup ∧ actualSeeds j a=(invocations j a).flatMap (ysFor j) := by
  have const (l : List Nat) (b : Bool) : l.filter (fun _ => b)=if b then l else [] := by
    cases b <;> induction l <;> simp_all
  refine ⟨unique_scopes j,?_⟩
  rw [actualSeeds,stages_val,List.filter_append,invocations,List.flatMap_append]
  congr 1
  · simp only [shallow,shallowCalls,ysFor,Invocation.center,attach,(original_order ..).2,
      List.filter_append,List.filter_map,Function.comp_def,canProbe]
    split
    · by_cases neq : T.par W.robot≠T.root <;>
        cases bit : (W.holes (T.par W.robot) || decide (0<a.count holes 1)) <;>
        simp only [neq,bit,if_false,if_true,List.filter_map,Function.comp_def,canProbe,
          const,List.map_nil,List.flatMap_cons,List.flatMap_nil,ysFor,Invocation.center,
          attach,(original_order ..).2,Bool.false_eq_true,and_true,and_false,List.append_nil,
          List.filter_nil,List.filter_append] <;> simp [neq,ysFor,Invocation.center,attach,(original_order ..).2,List.filter_map,Function.comp_def,canProbe,const,bit]
    · rfl
  · rw [Adj.cppDeep,(original_order ..).2]
    have aux (l : List Nat) (sub : ∀ v∈l,v∈j.adj.kids W.robot) :
        ((l.flatMap fun v =>
          let z := endpoint j.adj W.robot v
          z.ys.map (.deep z.path z.node)).filter (canProbe T W.robot W.holes a)) =
        ((l.filter fun v => decide (3≤(j.adj.g (endpoint j.adj W.robot v).node).length)).map
          (deepName j.adj W.robot)).flatMap (ysFor j) := by
      induction l with
      | nil => rfl
      | cons x xs ih =>
        rw [List.flatMap_cons,List.filter_append,ih (fun v m => sub v (.tail _ m))]
        simp only [(deep_order j (sub x (.head _))).2.2.2.1,List.filter_cons,decide_eq_true_eq]
        split <;> simp [ysFor,deepName,Invocation.center,attach,List.filter_map,
          Function.comp_def,canProbe,const]
    exact aux _ (fun _ h => h)
#print axioms invocation_order
end P2775Temporal.Scan.FinalIntegration
