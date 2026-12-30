import FinalIntegrationObjectLife
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def adjVec (f m : Nat) := Phys.fresh (min f m) (m-f)
def extended (f m : Nat) := Phys.fresh (min f m) (m-f+1)
def adjActs (x : Name) (f m : Nat) : List Act :=
  if f<m then
    [.make .adjusted f,.test (m-f+1),.append .adjusted (bulk f) (m-f),
     .sort .adjusted m,.give .adjusted x]
  else [.test (f-m+1),.make x m]

theorem adjust_scope (x : Name) (f m : Nat) (s : Heap) (K : Nat)
    (ok : used s+4*m+(m+1)≤K) :
    let v := adjVec f m
    Scope K s (adjActs x f m) ((x,v)::s) ∧ v.size=m ∧ v.cap≤2*m ∧
    amount (adjActs x f m)+actCost (.drop x v)=adjustFee f m 0 := by
  have a := local_life (min f m) (m-f)
  have size : (adjVec f m).size=m := a.2.2.1.trans (by omega)
  have cap : (adjVec f m).cap≤2*m := Nat.le_trans a.2.2.2.1 (by omega)
  have fee := a.2.2.2.2
  refine ⟨?_,size,cap,?_⟩
  · by_cases h : f<m
    · have g := a.1
      simp only [adjVec,Nat.min_eq_left (Nat.le_of_lt h)] at g size cap ⊢
      rw [adjActs,if_pos h]
      let w := Phys.fresh f (m-f)
      have b : used ((Name.adjusted,w)::s)+w.size+1≤K := by rw [used_cons]; unfold w; omega
      have t := Own.sort (s:=s) .adjusted w b
      rw [show w.size=m from size] at t
      refine .step (.make _ _ (by omega)) (.step (.test _ ?_) (.step (.grow _ _ _ _ (by omega) g)
        (.step t (.step (.give _ _ _ ?_) (.nil ?_)))))
      all_goals simp only [used_cons,bulk,w] <;> omega
    · simp only [adjActs,if_neg h,adjVec,Nat.min_eq_right (by omega : m≤f),
        Nat.sub_eq_zero_of_le (by omega : m≤f),Phys.fresh,Vec.batch]
      exact .step (.test _ (by omega)) (.step (.make _ _ (by omega))
        (.nil (by simp only [used_cons,bulk]; omega)))
  · simp only [adjVec,amount,adjActs,adjustFee,Nat.add_zero]
    split
    · rename_i h
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,actCost,
        Nat.min_eq_left (Nat.le_of_lt h),Nat.sub_eq_zero_of_le (Nat.le_of_lt h)] at fee ⊢
      omega
    · rename_i h
      have le : m≤f := by omega
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,actCost,
        Nat.min_eq_right le,Nat.sub_eq_zero_of_le le,Phys.fresh,Vec.batch,appendTape,bulk] at fee ⊢
      change _+0+_=_ at fee
      omega
#print axioms adjust_scope

def insertActs (f m : Nat) : List Act :=
  [.bump m,.append .yy (adjVec f m) 1,.shift m]

theorem insert_scope (f m : Nat) (s : Heap) (K : Nat) (ok : used s+4*(m+1)≤K) :
    let v := adjVec f m
    let w := extended f m
    Scope K ((.yy,v)::s) (insertActs f m) ((.yy,w)::s) ∧ w.size=m+1 ∧ w.cap≤2*(m+1) ∧
    amount (adjActs .yy f m)+amount (insertActs f m)+actCost (.drop .yy w)=
      adjustFee f m 1+2*m := by
  intro v w
  have a := adjust_scope .yy f m [] (4*m+(m+1)) (by simp [used])
  have g := local_life (min f m) (m-f+1)
  have z := fresh_one (min f m) (m-f)
  have u : v.size=m := a.2.1
  have b : v.cap≤2*m := a.2.2.1
  have t : w.size=m+1 := g.2.2.1.trans (by omega)
  have c : w.cap≤2*(m+1) := Nat.le_trans g.2.2.2.1 (by omega)
  refine ⟨?_,t,c,?_⟩
  · have o := Own.bump (K:=K) (s:=s) (v:=v) (by rw [used_cons]; omega)
    have p := Own.shift (K:=K) (s:=s) (v:=w) (by rw [used_cons]; omega)
    rw [u] at o
    rw [t,Nat.add_sub_cancel] at p
    exact .step o (.step (.grow _ _ _ _ (by omega) z.1)
      (.step p (.nil (by rw [used_cons]; omega))))
  · have d := a.2.2.2
    have h := z.2
    have y := (local_life (min f m) (m-f)).2.2.2.2
    have k := g.2.2.2.2
    rw [show amount (insertActs f m)=m+(consumed (appendTape (adjVec f m) 1)+(m+0)) from rfl]
    simp only [w,extended,actCost,adjVec,adjustFee,Nat.add_zero,life] at d h y k ⊢
    rw [appendTape,consume_join] at k
    change _ + (_ + consumed (appendTape (Phys.fresh (min f m) (m-f)) 1)) + _ = _ at k
    omega
#print axioms insert_scope

def forkActs (b : Vectors) (i g : Nat) (inside : List Act) :=
  adjActs .yy b.yf.length i ++ insertActs b.yf.length i ++ adjActs .gg b.gf.length g ++
  inside ++ [Act.drop .gg (adjVec b.gf.length g),.drop .yy (extended b.yf.length i)]

def forkHeap (b : Vectors) (i g : Nat) (s : Heap) : Heap :=
  (.gg,adjVec b.gf.length g)::(.yy,extended b.yf.length i)::s

theorem transfer_pair (b : Vectors) (i g : Nat) (s : Heap) (K : Nat)
    (ok : used s+4*(i+1)+4*g+(i+1)+(g+1)≤K) :
    let t := forkHeap b i g s
    used t≤used s+4*(i+1)+4*g ∧
    ∀ inside, Scope K t inside t → Scope K s (forkActs b i g inside) s ∧
      amount (forkActs b i g inside)=adjustFee b.yf.length i 1+2*i+adjustFee b.gf.length g 0+
        amount inside := by
  intro t
  let yy := extended b.yf.length i
  let gg := adjVec b.gf.length g
  have y := adjust_scope .yy b.yf.length i s K (by omega)
  have h := insert_scope b.yf.length i s K (by omega)
  have c : yy.cap≤2*(i+1) := h.2.2.1
  have p := adjust_scope .gg b.gf.length g ((.yy,yy)::s) K (by rw [used_cons]; omega)
  have d : gg.cap≤2*g := p.2.2.1
  have le : used t≤used s+4*(i+1)+4*g := by
    change used ((.gg,gg)::(.yy,yy)::s)≤_
    rw [used_cons,used_cons]; omega
  refine ⟨le,fun inside r => ⟨?_,?_⟩⟩
  · have f := (local_life (min b.yf.length i) (i-b.yf.length+1)).2.1
    have k := (local_life (min b.gf.length g) (g-b.gf.length)).2.1
    exact (((y.1.join h.1).join p.1).join r).join
      (.step (.drop _ _ (by change used t≤K; omega) k)
        (.step (.drop _ _ (by change used ((.yy,yy)::s)≤K; rw [used_cons]; omega) f) (.nil (by omega))))
  · have a := h.2.2.2
    have e := p.2.2.2
    rw [forkActs,amount_append,amount_append,amount_append,amount_append]
    change _+(actCost _+(actCost _+0))=_
    omega
#print axioms transfer_pair

end P2775Temporal.Scan.FinalIntegration
