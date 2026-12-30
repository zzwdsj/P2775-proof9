import FinalIntegrationNodeScope
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Exact range construction is one library operation. Growth and destruction
-- use the same executable arena as rows/cur, at unit element width.
theorem Life.weaken {k k' : Nat} {s t l} (h : Life k s l t) (le : k≤k') : Life k' s l t := by
  induction h with
  | nil f => exact .nil ⟨f.1,f.2.1,Nat.le_trans f.2.2 le⟩
  | step f a _ ih => exact .step ⟨f.1,f.2.1,Nat.le_trans f.2.2 le⟩ a ih
#print axioms Life.weaken

def appendTape (v : Vec) : Nat → List Micro
  | 0 => []
  | n+1 => appendTape v n ++ micro (v.batch n) (.push (v.batch n).size)

theorem append_life (v : Vec) (n : Nat) (fit : v.size≤v.cap) :
    Life (v.cap+4*(v.size+n)) (arena v) (appendTape v n) (arena (v.batch n)) ∧
    consumed (appendTape v n)+2*v.moved=n+2*(v.batch n).moved := by
  induction n with
  | zero => exact ⟨.nil (by simp [Fits,arena,fit]),rfl⟩
  | succ n ih =>
    have g := grow v n fit
    have p := owner_steps (v.batch n) (.push (v.batch n).size) g.2.1 rfl
    rw [appendTape,consume_join]
    constructor
    · apply (ih.1.weaken (by omega : v.cap+4*(v.size+n)≤v.cap+4*(v.size+(n+1)))).join
      have f := (grow v (n+1) fit).2.2.1
      have m := g.2.2.1
      apply p.weaken
      simp only [extra,applyVec,Vec.batch] at f ⊢
      split
      · have := (grow v n fit).2.1
        by_cases x : (v.batch n).size<(v.batch n).cap
        · rename_i bad
          simp only [Vec.push,if_pos x,Nat.lt_irrefl] at bad
        · have u := g.1
          simp only [Vec.push,if_neg x]
          omega
      · omega
    · rw [Vec.batch]
      have := consume_push (v.batch n) (v.batch n).size
      omega
#print axioms append_life

def bulk (c : Nat) := Vec.mk c c 0
def releaseTape (v : Vec) := micro v .drop

theorem local_life (c n : Nat) :
    let v := Phys.fresh c n
    Life (4*(c+n)) (arena (bulk c)) (appendTape (bulk c) n) (arena v) ∧
    Life v.cap (arena v) (releaseTape v) ⟨0,0,0,0⟩ ∧ v.size=c+n ∧ v.cap≤2*(c+n) ∧
    (1+c)+consumed (appendTape (bulk c) n)+(1+consumed (releaseTape v))=life c n := by
  intro v
  have g := grow (bulk c) n (Nat.le_refl _)
  have eq : v.size=c+n := g.1
  have small : v.cap≤2*(c+n) := by
    have h : v.cap≤max c (2*(c+n)) := g.2.2.1
    omega
  refine ⟨?_,drop_steps v g.2.1,eq,small,?_⟩
  · clear g eq small
    unfold v Phys.fresh
    induction n with
    | zero => exact .nil (by simp [arena,bulk,Fits]; omega)
    | succ n ih =>
      have g := grow (bulk c) n (Nat.le_refl _)
      have h := (vector_life c (n+1)).2 n (n+1) (by omega) (by omega)
      change (bulk c |>.batch n).cap + ((bulk c).batch n).push.cap≤_ at h
      rw [appendTape]
      apply (ih.weaken (by omega : 4*(c+n)≤4*(c+(n+1)))).join
      apply (owner_steps ((bulk c).batch n) (.push ((bulk c).batch n).size) g.2.1 rfl).weaken
      unfold extra
      change _+(if _ < ((bulk c).batch n).push.cap then ((bulk c).batch n).push.cap else 0)≤_
      split <;> omega
  · have h := (append_life (bulk c) n (Nat.le_refl _)).2
    change consumed _+2*0=n+2*v.moved at h
    rw [releaseTape,micro,consume_join,consume_retire,eq]
    change _ + (1+(_+0))=2+2*(c+n)+2*v.moved
    omega
#print axioms local_life

-- Each frame is named by the lexical variable within this invocation.
-- The two return transfers consume the callee owner. popArg ends the
-- by-value parameter while leaving the returned allocation attached.
inductive Name where
  | base | ready | locked | yy | gg | p | A | L | param | ret | adjusted
  | cache | tmpRow | taskLB | holeLB | side | tasks | holes | line | loc | init | graph | h
abbrev Heap := List (Name × Vec)
def used (s : Heap) := (s.map fun t => t.2.cap).sum

inductive Act where
  | make (id : Name) (k : Nat)
  | append (id : Name) (v : Vec) (k : Nat)
  | sort (id : Name) (k : Nat)
  | give (src dst : Name)
  | drop (id : Name) (v : Vec)
  | bump (k : Nat)
  | shift (k : Nat)
  | test (k : Nat)

def actCost : Act → Nat
  | .make _ k => 1+k
  | .append _ v k => consumed (appendTape v k)
  | .sort _ k => sortCharge k
  | .give .. => 0
  | .drop _ v => 1+consumed (releaseTape v)
  | .bump k | .shift k | .test k => k

inductive Own (K : Nat) : Heap → Act → Heap → Prop where
  | make {s} (x n) : used s+n≤K → Own K s (.make x n) ((x,bulk n)::s)
  | grow {s} (x : Name) (v : Vec) (n cap : Nat) :
      used s+cap≤K → Life cap (arena v) (appendTape v n) (arena (v.batch n)) →
      Own K ((x,v)::s) (.append x v n) ((x,v.batch n)::s)
  | below {s} (x : Name) (v : Vec) (y : Name) (w : Vec) (n cap : Nat) :
      used ((y,w)::s)+cap≤K → v.cap≤cap →
      Life cap (arena v) (appendTape v n) (arena (v.batch n)) →
      Own K ((y,w)::(x,v)::s) (.append x v n) ((y,w)::(x,v.batch n)::s)
  | sort {s} (x v) : used ((x,v)::s)+v.size+1≤K →
      Own K ((x,v)::s) (.sort x v.size) ((x,v)::s)
  | give {s} (x y v) : used ((x,v)::s)≤K → Own K ((x,v)::s) (.give x y) ((y,v)::s)
  | drop {s} (x v) : used ((x,v)::s)≤K → Life v.cap (arena v) (releaseTape v) ⟨0,0,0,0⟩ →
      Own K ((x,v)::s) (.drop x v) s
  | popArg {s} (x v w) : used ((x,v)::(.param,w)::s)≤K →
      Life w.cap (arena w) (releaseTape w) ⟨0,0,0,0⟩ →
      Own K ((x,v)::(.param,w)::s) (.drop .param w) ((x,v)::s)
  | bump {s v} : used ((.yy,v)::s)≤K → Own K ((.yy,v)::s) (.bump v.size) ((.yy,v)::s)
  | shift {s v} : used ((.yy,v)::s)≤K → Own K ((.yy,v)::s) (.shift (v.size-1)) ((.yy,v)::s)
  | test {s} (k : Nat) : used s≤K → Own K s (.test k) s

inductive Scope (K : Nat) : Heap → List Act → Heap → Prop where
  | nil {s} : used s≤K → Scope K s [] s
  | step {s t u a l} : Own K s a t → Scope K t l u → Scope K s (a::l) u

theorem Scope.join {K s t u l r} (h : Scope K s l t) (g : Scope K t r u) :
    Scope K s (l++r) u := by
  induction h with
  | nil => exact g
  | step a _ ih => exact .step a (ih g)
#print axioms Scope.join

theorem Scope.cut {K s t l} (h : Scope K s l t) (p q : List Act) (e : l=p++q) :
    ∃ m, Scope K s p m ∧ used m≤K ∧ Scope K m q t := by
  subst l
  induction p generalizing s with
  | nil =>
    have b : used s≤K := by
      cases h with
      | nil f => exact f
      | step a _ =>
        cases a <;> try omega
        case below => simp only [used,List.map_cons,List.sum_cons] at *; omega
        rename_i life rest
        have f := life.cut [] _ rfl
        obtain ⟨m,x,y,_⟩ := f
        simp only [play,Option.some.injEq] at x
        subst m
        simp only [Fits,arena] at y
        simp only [used,List.map_cons,List.sum_cons] at *
        omega
    exact ⟨_,.nil b,b,h⟩
  | cons a l ih =>
    cases h with
    | step o r =>
      obtain ⟨m,x,y,z⟩ := ih r
      exact ⟨_,.step o x,y,z⟩
#print axioms Scope.cut

theorem used_cons (x : Name) (v : Vec) (s : Heap) : used ((x,v)::s)=v.cap+used s := rfl
#print axioms used_cons

theorem fresh_one (c k : Nat) :
    let v := Phys.fresh c k
    Life (4*(c+(k+1))) (arena v) (appendTape v 1) (arena (Phys.fresh c (k+1))) ∧
    consumed (appendTape v 1)+2*v.moved=1+2*(Phys.fresh c (k+1)).moved := by
  intro v
  have fit : v.size≤v.cap := (grow (bulk c) k (Nat.le_refl _)).2.1
  refine ⟨?_,(append_life v 1 fit).2⟩
  change Life _ _ (micro v (.push v.size)) _
  apply (owner_steps v (.push v.size) fit rfl).weaken
  have h : v.cap+v.push.cap≤_ := (vector_life c (k+1)).2 k (k+1) (by omega) (by omega)
  simp only [extra,applyVec]
  split <;> omega
#print axioms fresh_one

def amount (l : List Act) := (l.map actCost).sum

theorem amount_append (l r : List Act) : amount (l++r)=amount l+amount r := by
  simp [amount,sum_append]
#print axioms amount_append

def prefixActs (x : Name) (m : Nat) : List Act :=
  [.make .param m,.sort .param m,.make .ret 1,.append .ret (bulk 1) m,
   .test (m+1),.give .ret x,.drop .param (bulk m)]

theorem prefix_scope (x : Name) (m : Nat) (s : Heap) (K : Nat) (ok : used s+prefixLive m≤K) :
    let w := Phys.fresh 1 m
    Scope K s (prefixActs x m) ((x,w)::s) ∧
    used ((x,w)::s)≤used s+prefixLive m ∧
    amount (prefixActs x m)+actCost (.drop x w)=prefixCharge m := by
  intro w
  have a := local_life 1 m
  have z := local_life m 0
  have b : w.cap≤2*(1+m) := a.2.2.2.1
  unfold prefixLive at *
  refine ⟨?_,by rw [used_cons]; omega,?_⟩
  · refine .step (.make _ _ (by omega)) ?_
    refine .step (.sort _ _ ?_) (.step (.make _ _ ?_) (.step (.grow _ _ _ _ ?_ a.1)
      (.step (.test _ ?_) (.step (.give _ _ _ ?_) (.step (.popArg _ _ _ ?_ z.2.1) (.nil ?_))))))
    all_goals simp only [used_cons,bulk,w,Phys.fresh] at b ⊢ <;> omega
  · have e := a.2.2.2.2
    have d := z.2.2.2.2
    simp only [amount,prefixActs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,actCost,
      prefixCharge,life_eq,debit,w,Phys.fresh,Vec.batch,appendTape,bulk] at d e ⊢
    change (1+m)+0+_= _ at d
    omega
#print axioms prefix_scope

end P2775Temporal.Scan.FinalIntegration
