import FinalRushExprIssue
namespace P2775Temporal.Scan.FinalIntegration.FinalRushExpr
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushRearSafe
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {M H D B : Nat}
local notation "AllIn" => RushRearSafe.Covers

-- 205–212. The prefix fixes both destination lengths, even for equal values.
def PushTrace (xs : List (Bool × Nat)) :=
  ∀ (p : List (Bool × Nat)) (f : Bool) (x : Nat) q, xs=p++(f,x)::q →
    let i := (selectRow true p).length
    let j := (selectRow false p).length
    Machine x ∧
    if f then Index i (selectRow true xs).length ∧
      routeOps xs 0 0=routeOps p 0 0++[.calc "ready.value" [x],.vector "ready" (.push i)]++
        routeOps q (i+1) j
    else Index j (selectRow false xs).length ∧
      routeOps xs 0 0=routeOps p 0 0++[.calc "locked.value" [x],.vector "locked" (.push j)]++
        routeOps q i (j+1)

theorem route_append (p q : List (Bool × Nat)) (i j : Nat) :
    routeOps (p++q) i j=routeOps p i j++
      routeOps q (i+(selectRow true p).length) (j+(selectRow false p).length) := by
  induction p generalizing i j with
  | nil => simp [selectRow,routeOps]
  | cons a p ih =>
    obtain ⟨f,x⟩ := a
    cases f <;> simp [routeOps,ih,selectRow,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem push_trace {xs : List (Bool × Nat)} (r : PrefixOK (selectRow true xs))
    (l : PrefixOK (selectRow false xs)) : PushTrace xs := by
  have small (f : Bool) : (selectRow f xs).length<4000 := by
    have h : PrefixOK (selectRow f xs) := by cases f <;> assumption
    have := h.1
    rw [cppPrefix_len] at this; omega
  intro p f x q eq i j
  have m : x∈selectRow f xs := List.mem_filterMap.mpr
    ⟨(f,x),by rw [eq]; simp,by simp⟩
  have mx : Machine x := by
    have h : PrefixOK (selectRow f xs) := by cases f <;> assumption
    have co := prefix_ops "v" h
    have so := (cons.mp (cons.mp (RushRearSafe.cat.mp (RushRearSafe.cat.mp co).1).1).2).1
    cases so with | sort _ _ val _ => exact val _ m
  have ix : Index (selectRow f p).length (selectRow f xs).length := by
    have lt := small f
    rw [eq] at lt ⊢
    simp [Index,selectRow] at lt ⊢
    omega
  refine ⟨mx,?_⟩
  cases f <;> simp only [Bool.false_eq_true,if_false,if_true] <;> refine ⟨ix,?_⟩ <;>
    rw [eq,route_append] <;> simp [routeOps,i,j]

-- 18. Back and next refer to successive contents of the growing p.
def PrefixSteps (v : List Nat) :=
  let p := cppPrefix v
  let s := ordered v
  p[0]?=some 0 ∧ ∀ i<v.length,
    Index i s.length ∧ Index i (i+1) ∧ Index (i+1) p.length ∧
    ∃ x y, s[i]?=some x ∧ p[i]?=some y ∧ p[i+1]?=some (y+x) ∧
      Machine ((y:Int)+x) ∧ (p.take (i+1))[i]?=some y ∧
      p.take (i+2)=p.take (i+1)++[y+x]

theorem prefix_steps {v : List Nat} (h : PrefixOK v) : PrefixSteps v := by
  unfold PrefixSteps
  intro p s
  have len : s.length=v.length := (show (ordered v).Perm v from nearest_perm id _).length_eq
  have plen : p.length=v.length+1 := cppPrefix_len _
  have cap := h.1
  change p.length≤4000 at cap
  have read := (running_spec s 0).2
  refine ⟨by simpa using read 0 (Nat.zero_le _),?_⟩
  intro i hi
  have is : i<s.length := by omega
  have iy : p[i]?=some (s.take i).sum := by simpa using read i (by omega)
  have e : p[i+1]?=some ((s.take i).sum+s[i]) := by
    have h1 := read (i+1) (by omega)
    rw [List.take_add_one,List.getElem?_eq_getElem is] at h1
    simpa only [Option.toList_some,sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add] using h1
  obtain ⟨x,ex,hx⟩ := (h.2 (i+1) (List.mem_range.mpr (by change i+1<p.length; omega))).2.2
  have eq := Option.some.inj (ex.symm.trans e)
  refine ⟨by unfold Index; omega,by unfold Index; omega,by unfold Index; omega,_,_,
    List.getElem?_eq_getElem is,iy,e,by unfold Machine; omega,?_,?_⟩
  · simpa using (List.getElem?_take_of_lt (l:=p) (show i<i+1 by omega)).trans iy
  · rw [List.take_add_one,e]; rfl

def ReadTail (v : List Nat) (k d : Nat) :=
  ∀ i, k≤i → i<v.length → Index i v.length ∧ Machine ((i:Int)+1) ∧
    ∃ x, v[i]?=some x ∧ (v.drop k)[i-k]?=some x ∧ Machine ((x:Int)+d)

theorem tail_reads {v : List Nat} {k d c : Nat} (h : Debit v k c d) : ReadTail v k d := by
  intro i lo hi
  obtain ⟨ix,inc,x,e,le⟩ := h.2.2 i hi
  exact ⟨ix,by unfold Machine; omega,x,e,by rw [List.getElem?_drop,Nat.add_sub_of_le lo,e],
    by unfold Machine; omega⟩
#print axioms route_append
#print axioms push_trace
#print axioms prefix_steps
#print axioms tail_reads
end P2775Temporal.Scan.FinalIntegration.FinalRushExpr
