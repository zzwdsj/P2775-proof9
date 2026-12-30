import SafeFinalLocal
import SafeFinalActual
import SafeFinalRetry
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local

variable {T : RootedTree} {W : World} {I : InputTree} {a : ForwardTables}

def JobSafe (j : Job T W) (a : ForwardTables) :=
  let M := initWidth T W.robot W.holes
  let K := a.count targets 1
  let H := a.count holes 1
  let base := j.adj.sideDepths W.holes W.robot ++ [0]
  K < T.vertices.length ∧ H < T.vertices.length ∧ K+H+1 ≤ 1999 ∧
  2*(K+1)*(K+H+1) ≤ 4000000 ∧ M ≤ 999 ∧ 6*M*M ≤ 5988006 ∧
  (∀ t i l : Nat, t<6 → i<M → l<M →
    Address M M t i 0 (l:Int) ∧ (t*M+i)*M+l<6*M*M) ∧
  base.length ≤ 999 ∧ PrefixOK base ∧
  (∀ l ∈ List.range (cppPrefix base).length,
    (cppPrefix base)[l]?.getD 0+l ≤ 999000 ∧ Machine ((l:Int)+1)) ∧
  (∀ z∈j.adj.seeds W.robot, SeedSafe j z) ∧
  (∀ x∈tickets j, PaymentSafe j a x) ∧
  (if 80≤T.vertices.length then RetrySafe j a 9 {} T.vertices.length
   else RetrySafe j a 1 {} infCost) ∧
  (∀ init, j.strict a init=some j.numeric) ∧ Machine (returnCode j.numeric.2)

theorem job_safe (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    JobSafe j a := by
  have hi := j.hi
  obtain ⟨k,h,_⟩ := capacity_totals j.vs j.va
  have w : initWidth T W.robot W.holes ≤ 999 := by unfold initWidth; omega
  have sq := Nat.mul_le_mul (show 6*initWidth T W.robot W.holes ≤ 5994 by omega) w
  obtain ⟨len,_,p,d⟩ := direct_safe j
  simp only [JobSafe,u.counts]
  refine ⟨k,h,by omega,?_,w,sq,(init_slots j).2.2.2,len,p,d,
    fun _ m => actual_seed j m,fun _ m => actual_pay j u m,?_,j.strict_eq u,?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul (show 2*(((rows T W.robot W.holes).map targets).sum+1)
      ≤ 2000 by omega) (show ((rows T W.robot W.holes).map targets).sum+
      ((rows T W.robot W.holes).map holes).sum+1 ≤ 2000 by omega)) (by decide)
  · split <;> apply retry_safe j u <;> simp [Limits,infCost] <;> omega
  · unfold Job.numeric
    split <;> exact numeric_result j _ _ _
#print axioms job_safe

def Safety {I : InputTree} {W : World} (b : Board I W) :=
  let line := W.robot::I.route W.robot
  let a := I.tables line W.holes
  (∀ u < I.n, Index u I.n ∧ Index (W.holes u).toNat 2 ∧ (I.g u).length ≤ I.n ∧
    (∀ v∈I.g u, Index v I.n) ∧
    ((I.g u).length=2 → Index 0 (I.g u).length ∧ Index 1 (I.g u).length)) ∧
  (∀ u < I.n, u≠I.t → (I.g u).length=2 → Index (cppNext (I.g u) (I.tree.par u)) I.n) ∧
  (∀ (u k : Nat), u<I.n → u≠I.t → I.tree.vertices.length<I.tree.dep u+k →
    ∀ A : Holes, (I.adjacency.collect A k u 1).length ≤ 999 ∧
      ∀ d∈I.adjacency.collect A k u 1, d ≤ 1000 ∧ Machine ((d:Int)+1)) ∧
  (∀ (x : Int) (len width : Nat), Index x len → 32 ≤ width →
    x.toNat < len ∧ (x.toNat:Int)=x ∧ len < 2^width ∧ x.toNat % (2^width)=x.toNat ∧ Machine len) ∧
  (∀ k (x : Label) hit, x.2 ≤ infCost → cppMin k x hit ≤ infCost ∧ Machine ((cppMin k x hit:Int)+4)) ∧
  (∀ v∈line, Index v I.n) ∧ a.D<I.n ∧ TableSafe a ∧
  (∀ (f : W.holes W.robot=true) (ne : W.robot≠I.t), JobSafe (b.job f ne) a) ∧
  Machine (returnCode b.numeric) ∧
  b.finalCode (some (0,0))=some (returnCode b.numeric) ∧
  b.finalCode none=b.finalCode (some (0,0))

theorem safety (b : Board I W) : Safety b := by
  have path := I.route_size b.start
  have hi := b.small
  have jobs := fun (f : W.holes W.robot=true) (ne : W.robot≠I.t) =>
    job_safe (b.job f ne) (I.located b.start (I.path_spec b.start) W.holes)
  refine ⟨?_,fun u hu ne two => (degree_two b u hu ne two).2.2,
    fun u k hu ne room A => collect_safe I.adjacency (by simpa [InputTree.tree] using b.small)
      A (I.valid_iff.mpr hu) ne room,
    fun _ _ _ h w => unsigned_index h w,row_threshold,(graph_access I hi _ b.start false).2.2.2.2.2.1,path,tables_safe b,jobs,?_,
    b.final_code _,(b.final_code none).trans (b.final_code _).symm⟩
  · intro u hu
    obtain ⟨a,c,d,_,e,_,g⟩ := graph_access I hi u hu (W.holes u)
    exact ⟨a,c,d,e,g⟩
  · unfold Board.numeric
    split
    · rw [I.path_spec b.start]
      dsimp only
      split
      · simp only [returnCode,Machine,List.length_cons]; omega
      split
      · unfold Job.numeric
        split <;> exact numeric_result _ _ _ _
      · simp [returnCode,Machine]
    · simp [returnCode,Machine]
#print axioms safety
end P2775Temporal.Scan.Phys

