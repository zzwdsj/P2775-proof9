import FinalRushLifeShutdown
namespace P2775Temporal.Scan.FinalIntegration.FinalRushLife
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushOwners
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

theorem used_cat (p q : Heap) : used (p++q)=used p+used q := by
  simp [used,sum_append]
#print axioms used_cat

theorem own_frame {K s t e} (o : Own K s e t) (w : Heap) :
    Own (K+used w) (s++w) e (t++w) := by
  have aux (s : Heap) : used (List.append s w)=used s+used w := used_cat ..
  cases o with
  | make => exact .make _ _ (by rw [used_cat]; omega)
  | grow _ _ _ _ _ g => exact .grow _ _ _ _ (by rw [aux]; omega) g
  | below _ _ _ _ _ _ _ a g =>
    exact .below _ _ _ _ _ _ (by simp only [used_cons,used_cat,aux] at *; omega) a g
  | sort => exact .sort _ _ (by simp only [used_cons,used_cat,aux] at *; omega)
  | give => exact .give _ _ _ (by simp only [used_cons,used_cat,aux] at *; omega)
  | drop _ _ _ g => exact .drop _ _ (by simp only [used_cons,used_cat,aux] at *; omega) g
  | popArg _ _ _ _ g => exact .popArg _ _ _ (by simp only [used_cons,used_cat,aux] at *; omega) g
  | bump => exact .bump (by simp only [used_cons,used_cat,aux] at *; omega)
  | shift => exact .shift (by simp only [used_cons,used_cat,aux] at *; omega)
  | test => exact .test _ (by rw [used_cat]; omega)
#print axioms own_frame

theorem frame {K s t l} (r : Scope K s l t) (w : Heap) :
    Scope (K+used w) (s++w) l (t++w) := by
  induction r with
  | nil h => exact .nil (by rw [used_cat]; omega)
  | step o _ ih => exact .step (own_frame o w) ih
#print axioms frame

-- This is a reservation, not a C++ allocation. Its lifetime is the whole
-- entries interval. Inside it the three branch owners have disjoint slots.
def localR (n : Nat) : Record → List Act
  | .entryOpen .. => [.make .side (branchSpace n)]
  | .entryClose .. => [.drop .side (bulk (branchSpace n))]
  | .interval u => payPart u.span
  | .localAct x => [x]
  | _ => []

def nodeR : Record → List NodeOp
  | .interval u => nodePart u.span
  | _ => []

def Lanes (j : Job T W) (a : ForwardTables) (K : Nat) (rs : List Record) :=
  Scope (entryLimit (entryWidth j a) (baseSize j)) [] (rs.flatMap entryActs) [] ∧
  Scope K [] (rs.flatMap (localR T.vertices.length)) [] ∧
  NodeRun j ([],none) (rs.flatMap nodeR) ([],none)

theorem lanes_empty (j : Job T W) (a : ForwardTables) (K : Nat) {rs : List Record}
    (e : rs.flatMap entryActs=[]) (g : rs.flatMap (localR T.vertices.length)=[])
    (f : rs.flatMap nodeR=[]) : Lanes j a K rs := by
  rw [Lanes,e,g,f]
  exact ⟨.nil (Nat.zero_le _),.nil (Nat.zero_le _),.nil (Nat.zero_le _)⟩
#print axioms lanes_empty

theorem lanes_cat {j : Job T W} {K p q} (x : Lanes j a K p) (y : Lanes j a K q) :
    Lanes j a K (p++q) := by
  simp only [Lanes,List.flatMap_append]
  exact ⟨x.1.join y.1,x.2.1.join y.2.1,x.2.2.join y.2.2⟩
#print axioms lanes_cat

theorem lanes_many {α : Type} {j : Job T W} {K} (xs : List α) (f : α → List Record)
    (h : ∀ x∈xs, Lanes j a K (f x)) : Lanes j a K (xs.flatMap f) := by
  induction xs with
  | nil => exact lanes_empty _ _ _ rfl rfl rfl
  | cons x xs ih => exact lanes_cat (h _ (.head _)) (ih fun y m => h _ (.tail _ m))
#print axioms lanes_many

def Allows (j : Job T W) (a : ForwardTables) (K : Nat) :=
  ∀ site, here j a site → localCells j a site≤K

theorem entries_lanes (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {core K B} (allow : Allows j a K) (joint : Joint j a core B) (weave : WeaveOK j a B core)
    (ent : Scope (6*entryWidth j a*entryWidth j a+4*baseSize j+prefixLive (baseSize j)) []
          ((entriesFlow j a B).flatMap entryActs) []) :
    Lanes j a K (entriesFlow j a B) := by
  let l := woven j a B
  let n := T.vertices.length
  let c := branchSpace n
  obtain ⟨_,nodes,pay,_⟩ := weave
  obtain ⟨ea,_,site,k,h,b,all,_⟩ := joint
  have le : c+k≤K := Nat.le_trans b (allow site h)
  have eq : (l.map Interval.span).flatMap payPart=(rear j a B).flatMap acts := pay.trans ea.symm
  obtain ⟨t,hs,_,tail⟩ := all _ [] (List.append_nil _).symm
  cases tail
  rw [← eq] at hs
  have hp : Scope K [(.side,bulk c)] ((l.map Interval.span).flatMap payPart) [(.side,bulk c)] := by
    apply (frame hs [(.side,bulk c)]).raise
    change k+(c+0)≤K
    omega
  have act : (entriesFlow j a B).flatMap (localR n) =
      [.make .side c]++(l.map Interval.span).flatMap payPart++[.drop .side (bulk c)] := by
    simp only [entriesFlow,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.flatMap_map,Function.comp_def,localR,List.nil_append,List.append_nil,l,c,n]
  have ns : (entriesFlow j a B).flatMap nodeR=(l.map Interval.span).flatMap nodePart := by
    simp only [entriesFlow,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.flatMap_map,Function.comp_def,nodeR,List.nil_append,List.append_nil,l]
  refine ⟨ent,?_,?_⟩
  · rw [act]
    have op : Scope K [] [.make .side c] [(.side,bulk c)] :=
      .step (.make _ _ (by change 0+c≤K; omega)) (.nil (by change c+0≤K; omega))
    exact (op.join hp).join (.step (.drop _ _ (by change c+0≤K; omega)
      (local_life c 0).2.1) (.nil (Nat.zero_le _)))
  · rw [ns,nodes]
    exact (global_nodes j u).2.1
#print axioms entries_lanes

theorem front_lanes (j : Job T W) {K d} (allow : Allows j a K) (md : d∈roundsUsed j)
    (v : Part) (m : v∈segments j a d) :
    Lanes j a K (frontFlow a T.vertices.length (a.count targets 1) (a.count holes 1) v) := by
  let n := T.vertices.length
  have h := ((front_flow a n (a.count targets 1) (a.count holes 1) v).2.1)
  have r := (front_scope n v).raise (show locals n v≤K from allow (.front d v) ⟨md,m⟩)
  rw [← h] at r
  have t (xs : List Act) : (xs.map Record.localAct).flatMap entryActs=[] ∧
      (xs.map Record.localAct).flatMap nodeR=[] := by
    induction xs <;> simp_all only [List.map_nil,List.flatMap_nil,List.map_cons,List.flatMap_cons,
      entryActs,nodeR,List.nil_append,and_self]
  refine ⟨?_,?_,?_⟩
  · simp only [frontFlow,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,entryActs,
      (t _).1,List.nil_append]
    exact .nil (Nat.zero_le _)
  · simp only [frontFlow,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.flatMap_map,
      Function.comp_def,localR,actRec] at r ⊢
    exact r
  · simp only [frontFlow,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,nodeR,
      (t _).2,List.nil_append]
    exact .nil (Nat.zero_le _)
#print axioms front_lanes

end P2775Temporal.Scan.FinalIntegration.FinalRushLife
