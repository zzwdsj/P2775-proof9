import TraceFinalFork
namespace P2775Temporal.Scan.TraceFinal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

variable {T : RootedTree}

-- Two projections of one DFS. Children occur in the stored adjacency order.
def collect (g : Nat → List Nat) (A : Holes) : Nat → Nat → Nat → Nat → Log
  | 0,_,_,_ => []
  | k+1,u,p,d =>
    [.calc "collect.push" [u,p,d,(A u).toNat]] ++
    (g u).flatMap (fun v => [.test "v!=p" (decide (v≠p))] ++
      if v=p then [] else collect g A k v u (d+1)) ++ [.test "collect.range" false]

def collectRoots (G : Adj T) (A : Holes) (name : String) (u : Nat) (skip : Option Nat) : Log :=
  let take := fun v => decide (v≠T.par u ∧ some v≠skip)
  let raw := fun H => ((G.g u).filter take).flatMap (fun v => G.collect H T.vertices.length v 1)
  let occ := raw (fun v => !A v)
  let free := raw A
  (G.g u).flatMap (fun v =>
    [.test "v!=parent" (decide (v≠T.par u))] ++
    (if v≠T.par u ∧ skip.isSome then [.test "v!=skip" (decide (some v≠skip))] else []) ++
    if take v then collect G.g A T.vertices.length v u 1 else []) ++
  [.test "roots.range" false,.sort (name++".0") occ (ordered occ),
    .sort (name++".1") free (ordered free)]

theorem raw_order (G : Adj T) (H : Holes) (u y : Nat) :
    let raw := fun skip => ((G.g u).filter fun v => decide (v≠T.par u ∧ some v≠skip)).flatMap
      (fun v => G.collect H T.vertices.length v 1)
    raw none=G.sideDepths H u ∧ raw (some y)=G.peerDepths H u y := by
  simp only [Adj.sideDepths,Adj.peerDepths,Adj.peers,Adj.kids,List.filter_filter]
  constructor <;> apply congrArg (List.flatMap _) <;> apply List.filter_congr <;>
    intro v _ <;> apply Bool.eq_iff_iff.mpr <;> simp [and_comm]
#print axioms raw_order

abbrev Key := Invocation × Bool × List Nat × List Nat
abbrev Action := Sum Log Seed
def seeds (xs : List Action) := xs.filterMap fun
  | .inl _ => none
  | .inr z => some z

def dispatch (G : Adj T) (s : Nat) (A : Holes) (body : Seed → Code) :
    List Key → List Action → Code
  | _,[] => []
  | seen,.inl es::xs => notes es ++ dispatch G s A body seen xs
  | seen,.inr z::xs =>
    let u := (invocation z).center s
    let y := tip z
    let k := G.seenKey A z
    notes (collectRoots G A "inner" y none ++
      [.key k.1 k.2.1 k.2.2.1 k.2.2.2 (decide (k∉seen))]) ++
    if k∈seen then dispatch G s A body seen xs
    else notes (collectRoots G A "peer" u (some y)) ++ body z ++
      dispatch G s A body (k::seen) xs

theorem dispatch_val (G : Adj T) (s : Nat) (A : Holes) (body : Seed → Code)
    (seen : List Key) (xs : List Action) :
    commits (dispatch G s A body seen xs)=
      (firstOnly (G.seenKey A) seen (seeds xs)).flatMap fun z => commits (body z) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons e xs ih =>
    cases e with
    | inl l => rw [dispatch,commits_app,notes_nil,List.nil_append]; exact ih seen
    | inr z =>
      have h : seeds (Sum.inr z::xs)=z::seeds xs := rfl
      rw [h,firstOnly,dispatch,commits_app,notes_nil,List.nil_append]
      split
      · exact ih _
      · rw [commits_app,commits_app,notes_nil,List.nil_append,ih,List.flatMap_cons]
#print axioms dispatch_val

def chainOps (g : Nat → List Nat) (A : Holes) (fork : Bool) :
    Nat → ChainStats → List Nat → Log
  | _,_,[] => []
  | p,q,u::us =>
    let t := q.push A u
    let two := decide ((g u).length=2)
    [.calc "degree" [u,(g u).length],.test "degree==2" two] ++
    (if two then [] else [.test "degree<3" (!fork)]) ++
    (if two || fork then [.read "h" u (A u).toNat] ++
      (if A u then [] else [.calc "blocked++;sum+=d" [t.d,t.blocked,t.total]]) else []) ++
    (if two then [.calc "next" [((g u)[0]?.getD 0 : Nat),((g u)[1]?.getD 0 : Nat),p,cppNext (g u) p,t.d+1]]
     else if fork then [.calc "blocked*d-sum" [t.blocked,t.d,t.blocked*t.d,t.total,t.cost]]
     else []) ++ chainOps g A fork u t us

def stage (es : Log) (l : List Seed) : List Action := .inl es::l.map Sum.inr

def deepStage (G : Adj T) (s : Nat) (A : Holes) (v : Nat) : List Action :=
  let z := G.cppLocate (T.vertices.length+1-T.dep v) [] s v
  let fork := decide (3≤(G.g z.node).length)
  stage (chainOps G.g A fork s ⟨0,0,0⟩ (z.path++[z.node]) ++
    if fork then collectRoots G A "other" s (some v) ++ [.vector "seen" (.make 0)] else [])
    (z.ys.map (.deep z.path z.node))

def canProbe (T : RootedTree) (s : Nat) (A : Holes) (a : ForwardTables) : Seed → Bool
  | .probe _ => A (T.par s) || decide (0<a.count holes 1)
  | _ => true

def shallow (G : Adj T) (s : Nat) : List Seed :=
  if 3≤(G.g s).length then (G.kids s).map Seed.child ++
    (if T.par s≠T.root then (G.kids s).map Seed.probe else []) else []

def stages (G : Adj T) (s : Nat) (A : Holes) (a : ForwardTables) : List Action :=
  let w := T.par s
  let test : Log := [.test "w!=t" (decide (w≠T.root))] ++
    if w=T.root then [] else [.read "h" w (A w).toNat] ++
      if A w then [] else [.read "holes" 1 (a.count holes 1)]
  let sh := if 3≤(G.g s).length then
      stage [.test "deg>=3" true,.vector "seen" (.make 0)] ((G.kids s).map Seed.child) ++
      stage (test ++ (if w≠T.root ∧ (A w || decide (0<a.count holes 1))=true then
        [.vector "seen" (.make 0)] else []))
        ((if w≠T.root then (G.kids s).map Seed.probe else []).filter (canProbe T s A a))
    else stage [.test "deg>=3" false] []
  sh ++ (G.kids s).flatMap (deepStage G s A)

theorem stage_seeds (es : Log) (l : List Seed) : seeds (stage es l)=l := by
  simp [seeds,stage,List.filterMap_map,Function.comp_def]
#print axioms stage_seeds

theorem seeds_app (xs ys : List Action) : seeds (xs++ys)=seeds xs++seeds ys := by
  exact List.filterMap_append
#print axioms seeds_app

theorem stages_val (G : Adj T) (s : Nat) (A : Holes) (a : ForwardTables) :
    seeds (stages G s A a)=(shallow G s++G.cppDeep s).filter (canProbe T s A a) := by
  have trivialFilter (l : List Nat) : l.filter (fun _ => true)=l := by induction l <;> simp_all
  have deep : seeds ((G.kids s).flatMap (deepStage G s A))=
      (G.cppDeep s).filter (canProbe T s A a) := by
    unfold Adj.cppDeep
    induction G.kids s with
    | nil => rfl
    | cons v vs ih =>
      rw [List.flatMap_cons,List.flatMap_cons,seeds_app,List.filter_append,ih]
      simp [deepStage,stage_seeds,List.filter_map,Function.comp_def,canProbe,trivialFilter]
  unfold stages shallow
  dsimp only
  rw [seeds_app,deep,List.filter_append]
  split <;> simp only [seeds_app,stage_seeds,List.filter_append,List.filter_nil]
  simp [List.filter_map,Function.comp_def,canProbe,trivialFilter]
#print axioms stages_val

def entries (G : Adj T) (s : Nat) (A : Holes) (a : ForwardTables) (B : Nat) : Run Calls :=
  let base := G.sideDepths A s ++ [0]
  let M := min ((G.sideDepths A s).length+1+2) (a.count targets 1)+1
  let code := direct base M (a.count holes 1) B ++
    dispatch G s A (atSeed G s A a M B) [] (stages G s A a)
  let z := issue M code (fun _ => infCost)
  let r := sweep M z.2 (initStates M) 0
  ([.read "line" 1 (T.par s),.read "tasks" 1 (a.count targets 1),
    .calc "H M init" [base.length,M,6*M,6*M*M],.vector "init" (.make (6*M*M))]++
    z.1++r.1++[.vector "p" .drop,.vector "base" .drop,.vector "init" .drop],r.2)

theorem entries_val (G : Adj T) (s : Nat) (A : Holes) (a : ForwardTables) (B : Nat) :
    (entries G s A a B).2=G.entryAt s A a B := by
  simp only [entries,sweep_val,issue_val,commits_app,direct_val,dispatch_val,
    stages_val,seed_val,Adj.entryAt,readInit,fillInit,shallow]
  rfl
#print axioms entries_val

end P2775Temporal.Scan.TraceFinal
