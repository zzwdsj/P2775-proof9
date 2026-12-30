import FinalRushLifeHistory
namespace P2775Temporal.Scan.FinalIntegration.FinalRushLife
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushOwners
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def maxCells (n : Nat) := 1572*(n*n)
def entryCap (j : Job T W) (a : ForwardTables) := entryLimit (entryWidth j a) (baseSize j)
def fixedCap (j : Job T W) (a : ForwardTables) := quota j a-entryCap j a-seenCells j

def PeakAll (j : Job T W) (a : ForwardTables) (core : Log) (K : Nat) :=
  ∀ dp, AtStorage j core dp → quota j a+K+dp≤maxCells T.vertices.length

theorem uniform (j : Job T W) {core}
    (lim : ∀ dp, AtStorage j core dp → ∀ s, here j a s →
      quota j a+localCells j a s+dp≤maxCells T.vertices.length) :
    ∃ K, Allows j a K ∧ PeakAll j a core K := by
  classical
  have least (n : Nat) (h : Allows j a n) : ∃ k, Allows j a k ∧ ∀ m, Allows j a m → k≤m := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases e : ∃ m, m<n ∧ Allows j a m
      · obtain ⟨m,l,b⟩ := e
        exact ih m l b
      · exact ⟨n,h,fun m g => Nat.le_of_not_lt fun t => e ⟨m,t,g⟩⟩
  have z : AtStorage j core 0 := ⟨[],core,rfl,.inl rfl⟩
  obtain ⟨k,f,h⟩ := least (maxCells T.vertices.length) (by
    intro s m
    have := lim 0 z s m
    omega)
  refine ⟨k,f,?_⟩
  intro dp d
  have zero := lim dp d .idle trivial
  have q := h (maxCells T.vertices.length-(quota j a+dp)) (by
    intro s m
    have := lim dp d s m
    omega)
  omega
#print axioms uniform

structure Snapshot where
  dp : DHeap
  entry : Mem
  temp : Mem
  set : NodeState

def live (j : Job T W) (a : ForwardTables) (s : Snapshot) :=
  fixedCap j a+size s.entry+size s.temp+nodeUse j s.set+total s.dp

def Between (k : Nat) (p q : List Atom) (h : Mem) :=
  ReplayH k [] p h ∧ bound k h ∧ ReplayH k h q []

def Checkpoint (j : Job T W) (a : ForwardTables) (core : Log) (K : Nat)
    (x y : List Beat) (s : Snapshot) :=
  dpCut j core (x.filterMap srcOf) (y.filterMap srcOf) s.dp ∧
  Between (entryCap j a) (x.filterMap entryOf) (y.filterMap entryOf) s.entry ∧
  Between K (x.filterMap localOf) (y.filterMap localOf) s.temp ∧
  NodeRun j ([],none) (x.filterMap nodeOf) s.set ∧
  NodeRun j s.set (y.filterMap nodeOf) ([],none) ∧
  live j a s≤maxCells T.vertices.length

def Common (j : Job T W) (a : ForwardTables) (core : Log) (l : History) :=
  let xs := timeline T.vertices.length l
  xs.filterMap srcOf=l ∧
  ∃ K, Allows j a K ∧ PeakAll j a core K ∧
    ∀ x y, xs=x++y → ∃ state, Checkpoint j a core K x y state

theorem common_cut (j : Job T W) {core K v out} {l : History}
    (script : Script 0 (tape core) (batches j) (trims j))
    (eq : detailsOf l=decorated core v out) (h : Lanes j a K (recordsOf l))
    (allow : Allows j a K) (peak : PeakAll j a core K) : Common j a core l := by
  obtain ⟨src,e,r,n⟩ := projections T.vertices.length l
  refine ⟨src,K,allow,peak,?_⟩
  intro x y cut
  rw [cut,List.filterMap_append] at src e r n
  obtain ⟨d,dp⟩ := history_dp j script eq _ _ src.symm
  obtain ⟨u,ul,uf,ur⟩ := (micro_scope h.1).split _ _ e.symm
  obtain ⟨t,tl,tf,tr⟩ := (micro_scope h.2.1).split _ _ r.symm
  obtain ⟨m,ml,mf,mr⟩ := h.2.2.cut _ _ n.symm
  refine ⟨⟨d,u,t,m⟩,dp,⟨ul,uf,ur⟩,⟨tl,tf,tr⟩,ml,mr,?_⟩
  obtain ⟨w,g,z⟩ := dp.2.2.1
  have p := peak w g
  have le : entryCap j a+seenCells j≤quota j a := by unfold quota entryCap; omega
  change size u≤entryCap j a at uf
  change size t≤K at tf
  change quota j a-entryCap j a-seenCells j+size u+size t+nodeUse j m+total d≤_
  omega
#print axioms common_cut

noncomputable section
theorem from_audits (b : Board I W) {es v out} (full : Full b es v out)
    (file : FileSafe b es v out) (dp : FullDP b es)
    (exec : Executes b zeroed es v out) (f : W.holes W.robot=true)
    (bad : (line I W).all W.holes=false) :
    ∃ ne : W.robot≠I.t, Common (b.job f ne) (I.tables (line I W) W.holes)
      (solve b zeroed).1 (instanceFlow b v out) := by
  let a := I.tables (line I W) W.holes
  let core := (solve b zeroed).1
  obtain ⟨ne,_,_,_,_,_,joints,lim⟩ := full.2.2.2.2.2 f bad
  let j := b.job f ne
  have u : Located a I.tree.vertices.length 1 (rows I.tree W.robot W.holes) :=
    I.located b.start (I.path_spec b.start) W.holes
  obtain ⟨recEq,detEq,_,_,_,casesF⟩ := file
  rw [dif_pos f,if_neg (by simp [bad])] at casesF
  obtain ⟨_,_,_,_,weaves⟩ := casesF
  rw [FullDP,dif_pos f,if_neg (by simp [bad])] at dp
  obtain ⟨_,script,_⟩ := dp
  have ts : tape es=tape core := by rw [exec.2.1,tape,strip_app]; exact List.append_nil _
  rw [ts] at script
  obtain ⟨K,allow,pk⟩ := uniform j (a:=a) (core:=core) lim
  have data : PassData j a core := fun d md =>
    ⟨(joints d md).1,(weaves d md).1,(weaves d md).2.1⟩
  refine ⟨ne,common_cut j script detEq ?_ allow pk⟩
  rw [recEq]
  apply around
  rw [sourceBody]

  rw [dif_pos f,if_neg (by simp [bad]),dif_pos ne]
  exact lanes_cat (lanes_empty _ _ _ rfl rfl rfl)
    (lanes_cat (lanes_empty _ _ _ rfl rfl rfl) (rounds j u data allow))
#print axioms from_audits
end

end P2775Temporal.Scan.FinalIntegration.FinalRushLife
