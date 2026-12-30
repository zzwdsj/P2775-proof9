import TraceFinalCapacity
import CostFinalExit
import SafeFinalSafety
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

abbrev Walk := List (Option Tick × Log)
def ops (l : Walk) := l.flatMap Prod.snd
def ticks (l : Walk) := l.filterMap Prod.fst

def scan (p : Nat) (f : Nat → TraceFinal.Run Search) (body : Nat → Walk) : List Nat → Walk
  | [] => [(none,[.test "path.range" false])]
  | v::vs =>
    (some (.edge v),[.test "v!=p" (decide (v≠p))]) ::
      (if v=p then scan p f body vs else body v ++
        match (f v).2 with
        | .miss => scan p f body vs
        | _ => [])

theorem scan_eq (p : Nat) (f : Nat → TraceFinal.Run Search) (body : Nat → Walk)
    (ih : ∀ v, ops (body v)=(f v).1) (vs : List Nat) :
    ops (scan p f body vs)=(visitNext p f vs).1 ∧
    ticks (scan p f body vs)=scanTicks p (fun v => (f v).2) (fun v => ticks (body v)) vs := by
  induction vs with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs recu =>
    unfold ops ticks at *
    rw [scan,visitNext,scanTicks]
    by_cases e : v=p
    · simp only [if_pos e,List.flatMap_cons,List.filterMap_cons,pre,recu,true_and]
    cases h : (f v).2 <;>
      simp only [if_neg e,List.flatMap_cons,List.filterMap_cons,pre,List.flatMap_append,
        List.filterMap_append,List.append_nil,ih,recu,h,true_and]
#print axioms scan_eq

def dfs (g : Nat → List Nat) (t : Nat) : Nat → Nat → Nat → List Nat → Walk
  | 0,_,_,_ => []
  | k+1,u,p,l =>
    let f := fun v => path g t k v u (l++[u])
    (some (.enter u),[.calc "path" [u,p],.vector "line" (.push l.length),
      .test "u==t" (decide (u=t))]) ::
    (if u=t then [(some .leave,[])] else
      scan p f (fun v => dfs g t k v u (l++[u])) (g u) ++
      match (visitNext p f (g u)).2 with
      | .miss => [(some .pop,[.vector "line" (.resize l.length)]),(some .leave,[])]
      | _ => [(some .leave,[])])

theorem dfs_eq (g : Nat → List Nat) (t k u p : Nat) (l : List Nat) :
    ops (dfs g t k u p l)=(path g t k u p l).1 ∧
    ticks (dfs g t k u p l)=pathTicks g t k u p l := by
  induction k generalizing u p l with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := scan_eq p (fun v => path g t k v u (l++[u]))
      (fun v => dfs g t k v u (l++[u])) (fun v => (ih v u _).1) (g u)
    simp only [path_val,fun v => (ih v u (l++[u])).2] at b
    unfold ops at a
    unfold ticks at b
    rw [dfs,path,pathTicks]
    by_cases e : u=t
    · simp [ops,ticks,e]
    simp only [if_neg e,ops,ticks,List.flatMap_cons,List.filterMap_cons,List.flatMap_append,
      List.filterMap_append,a,b,visit_val,path_val,List.append_assoc]
    cases visit (fun v => cppPath g t k v u (l++[u])) ((g u).filter (· != p)) <;>
      simp
#print axioms dfs_eq

def allReads (A : Holes) (l : List Nat) :=
  l.takeWhile A ++ (l.dropWhile A).take 1

theorem all_eq (A : Holes) (l : List Nat) :
    (allFree A l).1=(allReads A l).map (fun u => Op.read "h" u (A u).toNat) ++
      (if l.all A then [.test "all_of.end" true] else []) ∧
    (allReads A l).length + (l.all A).toNat=(l.takeWhile A).length+1 ∧
    (allReads A l).Sublist l := by
  induction l with
  | nil => simp [allReads,allFree]
  | cons u l ih =>
    unfold allReads at *
    cases e : A u with
    | false => simp [allFree,pre,e]
    | true =>
      simp [allFree,pre,e,ih.1,ih.2.2]
      have h := ih.2.1
      simp at h
      omega
#print axioms all_eq
end P2775Temporal.Scan.FinalIntegration
