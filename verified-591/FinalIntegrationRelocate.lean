import FinalIntegrationCheckpoint
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- One vector, in units of its element type. Zero next means no staging buffer.
structure Arena where
  used : Nat
  cap : Nat
  built : Nat := 0
  next : Nat := 0

inductive Micro where
  | allocate (n : Nat)
  | copy (i : Nat)
  | destroy (i : Nat)
  | replace
  | construct (i : Nat)
  | release

def microStep (s : Arena) : Micro → Option Arena
  | .allocate n => if s.next=0 ∧ s.built=0 ∧ s.cap<n then some {s with next:=n} else none
  | .copy i => if i=s.built ∧ i<s.used ∧ i<s.next then some {s with built:=i+1} else none
  | .destroy i => if i+1=s.used then some {s with used:=i} else none
  | .replace => if s.used=0 ∧ 0<s.next then some ⟨s.built,s.next,0,0⟩ else none
  | .construct i => if s.next=0 ∧ i=s.used ∧ i<s.cap then some {s with used:=i+1} else none
  | .release => if s.used=0 ∧ s.next=0 then some ⟨0,0,0,0⟩ else none

def Fits (s : Arena) (limit : Nat) :=
  s.used≤s.cap ∧ s.built≤s.next ∧ s.cap+s.next≤limit

def play (s : Arena) : List Micro → Option Arena
  | [] => some s
  | e::es => (microStep s e).bind (fun t => play t es)

inductive Life (limit : Nat) : Arena → List Micro → Arena → Prop where
  | nil {s} : Fits s limit → Life limit s [] s
  | step {s e t es u} : Fits s limit → microStep s e=some t → Life limit t es u →
      Life limit s (e::es) u

theorem Life.join {k s t u xs ys} (h : Life k s xs t) (g : Life k t ys u) :
    Life k s (xs++ys) u := by
  induction h with
  | nil => exact g
  | step f a _ ih => exact .step f a (ih g)
#print axioms Life.join

theorem Life.exec {k s t xs} (h : Life k s xs t) : play s xs=some t := by
  induction h with
  | nil => rfl
  | step _ a _ ih => rw [play,a]; exact ih
#print axioms Life.exec

theorem Life.cut {k s t xs} (h : Life k s xs t) (l r : List Micro) (e : xs=l++r) :
    ∃ m, play s l=some m ∧ Fits m k ∧ play m r=some t := by
  subst xs
  induction l generalizing s with
  | nil =>
    refine ⟨s,rfl,?_,h.exec⟩
    cases h <;> assumption
  | cons x xs ih =>
    cases h with
    | step f eq tail =>
      obtain ⟨m,p,g,q⟩ := ih tail
      exact ⟨m,by rw [play,eq]; exact p,g,q⟩
#print axioms Life.cut

def clones (n : Nat) := (List.range n).map Micro.copy
def retire (n k : Nat) := (List.range' k (n-k)).reverse.map Micro.destroy

theorem clone_steps {k n c d : Nat} (f : n≤c) (g : c<d) (b : c+d≤k)
    (i : Nat) (h : i≤n) :
    Life k ⟨n,c,0,d⟩ (clones i) ⟨n,c,i,d⟩ := by
  induction i with
  | zero => exact .nil (by unfold Fits; simp; omega)
  | succ i ih =>
    rw [clones,List.range_succ,List.map_append]
    exact (ih (by omega)).join (.step (by simp [Fits]; omega)
      (by simp [microStep,show i<n by omega,show i<d by omega]) (.nil (by simp [Fits]; omega)))
#print axioms clone_steps

theorem retire_steps {k c n p d : Nat} (f : n≤c) (g : p≤d) (b : c+d≤k)
    (i : Nat) (h : i≤n) :
    Life k ⟨n,c,p,d⟩ (retire n i) ⟨i,c,p,d⟩ := by
  generalize e : n-i=m
  induction m generalizing n with
  | zero =>
    have eq : n=i := by omega
    subst n
    simp only [retire,Nat.sub_self,List.range'_zero,List.reverse_nil,List.map_nil]
    exact .nil ⟨f,g,b⟩
  | succ m ih =>
    have eq : n=i+m+1 := by omega
    subst n
    rw [retire,e,List.range'_concat,List.reverse_append,List.map_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.map_cons,List.map_nil,List.cons_append]
    refine .step (t:=⟨i+m,c,p,d⟩) ⟨f,g,b⟩ (by simp [microStep]) ?_
    have t := ih (n:=i+m) (by omega) (by omega) (by omega)
    simpa [retire,show i+m-i=m by omega] using t
#print axioms retire_steps

def relocate (n d : Nat) := Micro.allocate d :: (clones n ++ retire n 0 ++ [.replace])

theorem relocate_steps {n c d k : Nat} (f : n≤c) (g : c<d) (b : c+d≤k) :
    Life k ⟨n,c,0,0⟩ (relocate n d) ⟨n,d,0,0⟩ := by
  refine .step (by simp [Fits]; omega) (t:=⟨n,c,0,d⟩) (by simp [microStep,g]) ?_
  exact ((clone_steps f g b n (Nat.le_refl _)).join
    (retire_steps f (by omega) b 0 (Nat.zero_le _))).join
    (.step (by simp [Fits]; omega) (by simp [microStep,show 0<d by omega]) (.nil (by simp [Fits]; omega)))
#print axioms relocate_steps

def microCost : Micro → Nat
  | .copy _ | .destroy _ | .construct _ => 1
  | _ => 0

def consumed (es : List Micro) := (es.map microCost).sum

theorem consume_join (x y : List Micro) : consumed (x++y)=consumed x+consumed y := by
  simp [consumed,sum_append]
#print axioms consume_join

theorem consume_retire (n i : Nat) : consumed (retire n i)=n-i := by
  simp [consumed,retire,List.map_map,Function.comp_def,microCost,List.map_const']
#print axioms consume_retire

theorem consume_relocate (n d : Nat) : consumed (relocate n d)=2*n := by
  change consumed ([.allocate d]++(clones n++retire n 0++[.replace]))=_
  rw [consume_join,consume_join,consume_join,consume_retire]
  simp [consumed,clones,List.map_map,Function.comp_def,microCost,List.map_const',Nat.two_mul]
#print axioms consume_relocate

end P2775Temporal.Scan.FinalIntegration
