import ProgramExec
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

structure ChainStats where
  d : Nat
  blocked : Nat
  total : Nat
  deriving DecidableEq

def ChainStats.push (A : Holes) (q : ChainStats) (u : Nat) :=
  if A u then ChainStats.mk (q.d+1) q.blocked q.total
  else ChainStats.mk (q.d+1) (q.blocked+1) (q.total+(q.d+1))

def countChain (A : Holes) (l : List Nat) := l.foldl (ChainStats.push A) ⟨0,0,0⟩

variable {T : RootedTree} {u s : Nat} {l : List Nat}
theorem count_chain (A : Holes) (d : Deep T s l u)
    (v : ∀ x∈s::(l++[u]), T.valid x) :
    countChain A (l++[u])=⟨l.length+1,(blockedList A (l++[u])).length,
      ((blockedList A (l++[u])).map (T.cutTree.distance s)).sum⟩ := by
  have last {l : List Nat} {u : Nat} (q : Deep T s l u)
      (a : ∀ x∈s::(l++[u]), T.valid x) :
      T.cutTree.distance s u=l.length+1 := by
    have := (descent_metric q.descent a).2 u (by simp)
    have := (q.depths a).1
    omega
  induction d with
  | @first u ne c =>
    have e := last (.first ne c) v
    cases h : A u <;> simp [countChain,ChainStats.push,blockedList,h,e]
  | @next p u x q c nf ih =>
    have e := last (.next q c nf) v
    have sub : ∀ y∈s::(p++[u]), T.valid y := by
      intro y m
      apply v
      simp at m ⊢
      exact m.imp_right (fun g => g.imp_right (fun j => Or.inl j))
    rw [countChain,List.foldl_append,← countChain,ih sub]
    cases h : A x <;> cases a : A u <;>
      simp [ChainStats.push,blockedList,h,a,List.filter_cons,sum_join,e] <;> omega
#print axioms count_chain

def ChainStats.cost (q : ChainStats) := q.blocked*q.d-q.total

theorem chain_values (A : Holes) (d : Deep T s l u)
    (v : ∀ x∈s::(l++[u]), T.valid x) :
    let q := countChain A (l++[u])
    q.blocked=blockedCount T A (chainRegion l u) ∧ q.cost=chainPrice T A s l u := by
  rw [count_chain A d v]
  simp only [ChainStats.cost,chainPrice,d.blocked v,and_self]
#print axioms chain_values

theorem chain_limits (A : Holes) (xs : List Nat) :
    let q := countChain A xs
    q.d=xs.length ∧ q.blocked≤q.d ∧ q.total≤q.blocked*q.d := by
  suffices ∀ l : List Nat,
      let q := countChain A l.reverse
      q.d=l.length ∧ q.blocked≤q.d ∧ q.total≤q.blocked*q.d by
    simpa using this xs.reverse
  intro l
  induction l with
  | nil => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons x l ih =>
    rw [List.reverse_cons,countChain,List.foldl_append,← countChain]
    dsimp only at ih
    cases h : A x <;>
      simp only [List.foldl_cons,List.foldl_nil,ChainStats.push,h,if_true,Bool.false_eq_true,
        if_false,List.length_cons,Nat.succ_mul,Nat.mul_succ] <;> omega
#print axioms chain_limits

theorem chain_int (A : Holes) (d : Deep T s l u) (v : ∀ x∈s::(l++[u]), T.valid x)
    (hi : T.vertices.length<1000) :
    let q := countChain A (l++[u])
    q.d<1000 ∧ q.blocked≤q.d ∧ q.total≤q.blocked*q.d ∧ q.blocked*q.d≤998001 ∧
    (q.blocked:Int)*q.d-q.total=(chainPrice T A s l u:Int) := by
  intro q
  obtain ⟨eq,b,t⟩ := chain_limits A (l++[u])
  have := depth_size (v u (by simp))
  have := (d.depths v).1
  rw [List.length_append,List.length_singleton] at eq
  have lim : q.d≤999 := by unfold q; omega
  refine ⟨by omega,b,t,Nat.mul_le_mul (Nat.le_trans b lim) lim,?_⟩
  rw [← (chain_values A d v).2,ChainStats.cost,Int.ofNat_sub t,Int.natCast_mul]
#print axioms chain_int
end Scan
end P2775Temporal
