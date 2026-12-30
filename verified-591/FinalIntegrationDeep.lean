import FinalIntegrationWhole
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Each cons is a taken while iteration. The final degree test is separate.
inductive Follow (G : Adj T) : Nat → Nat → List Nat → Nat → List Nat → Prop where
  | stop {p u} : T.valid u → u≠T.root → T.par u=p → (G.g u).length≠2 →
      Follow G p u [] u (if (G.g u).length<3 then [] else (G.g u).filter (· != p))
  | next {p u xs v ys} : T.valid u → u≠T.root → T.par u=p → (G.g u).length=2 →
      Follow G u (cppNext (G.g u) p) xs v ys → Follow G p u (u::xs) v ys

theorem raw_follow (G : Adj T) {k u p : Nat} (vu : T.valid u) (nu : u≠T.root)
    (par : T.par u=p) (fuel : T.vertices.length<T.dep u+k) (l : List Nat) :
    let z := G.cppLocate k l p u
    ∃ xs, z.path=l++xs ∧ Follow G p u xs z.node z.ys ∧ (xs++[z.node]).length≤k := by
  induction k generalizing p u l with
  | zero => have := depth_size vu; omega
  | succ k ih =>
    dsimp only
    rw [Adj.cppLocate]
    split
    · rename_i two
      have e := G.cpp_next vu nu par two
      obtain ⟨vv,nv,pv⟩ := (G.kid vu nu (y:=cppNext (G.g u) p)).mp (by simp [e])
      have dep := T.depth_step _ vv nv
      rw [pv] at dep
      obtain ⟨xs,eq,r,le⟩ := ih vv nv pv (by omega) (l++[u])
      exact ⟨u::xs,by simpa [List.append_assoc] using eq,.next vu nu par two r,
        by simpa using Nat.succ_le_succ le⟩
    · rename_i nt
      exact ⟨[],(List.append_nil _).symm,.stop vu nu par nt,by simp⟩
#print axioms raw_follow

def hAccess : Op → Option Nat
  | .read "h" i _ => some i
  | _ => none

theorem Follow.observed {G : Adj T} {p u v : Nat} {xs ys : List Nat}
    (h : Follow G p u xs v ys) (A : Holes) (q : ChainStats) :
    (xs++[v]).head?=some u ∧ T.valid v ∧ v≠T.root ∧ (G.g v).length≠2 ∧
    ys=(if 3≤(G.g v).length then G.kids v else []) ∧
    (chainOps G.g A (decide (3≤(G.g v).length)) p q (xs++[v])).filterMap hAccess=
      xs++(if 3≤(G.g v).length then [v] else []) := by
  induction h generalizing q with
  | @stop p u vu nu par nt =>
    subst p
    refine ⟨rfl,vu,nu,nt,?_,?_⟩
    · by_cases e : 3≤(G.g u).length
      · rw [if_pos e,if_neg (by omega)]; rfl
      · rw [if_neg e,if_pos (by omega)]
    · by_cases e : 3≤(G.g u).length <;> cases b : A u <;>
        simp [chainOps,e,nt,b,hAccess]
  | @next p u xs v ys vu nu par two r ih =>
    obtain ⟨_,vv,nv,nt,eq,rd⟩ := ih (q.push A u)
    refine ⟨rfl,vv,nv,nt,eq,?_⟩
    rw [List.cons_append,chainOps]
    cases b : A u <;>
      simp only [two,decide_true,if_true,Bool.true_or,List.filterMap_append,
        List.filterMap_cons,List.filterMap_nil,hAccess,rd,b,Bool.false_eq_true,if_false,
        List.nil_append,List.cons_append]
#print axioms Follow.observed

def XorSafe (I : InputTree) (last : Nat) : Nat → List Nat → Prop
  | _,[] => True
  | p,u::xs =>
    let g := I.g u
    let x := g[0]?.getD 0
    let y := g[1]?.getD 0
    Index u I.n ∧ Index p I.n ∧ Index 0 g.length ∧ Index 1 g.length ∧
    g.length=2 ∧ x ^^^ y < 1024 ∧ x ^^^ y ^^^ p < 1024 ∧
    (xs++[last]).head?=some (x ^^^ y ^^^ p) ∧ XorSafe I last u xs

theorem follow_xor (b : Board I W) {p u v : Nat} {xs ys : List Nat}
    (h : Follow I.adjacency p u xs v ys) (hp : p<I.n) :
    XorSafe I v p xs := by
  induction h with
  | stop => trivial
  | @next p u xs v ys vu nu par two r ih =>
    have hu := I.valid_iff.mp vu
    have g := graph_access I b.small u hu true
    have d : (I.g u).length=2 := two
    have lt (i : Nat) (hi : i<(I.g u).length) : (I.g u)[i]?.getD 0<1000 := by
      rw [List.getElem?_eq_getElem hi]
      exact Nat.lt_trans (I.edge u hu _ (List.getElem_mem hi)).1 b.small
    have x := cpp_xor_bound (lt 0 (by omega)) (lt 1 (by omega)) (Nat.lt_trans hp b.small)
    exact ⟨g.1,by have := b.small; unfold Index; omega,(g.2.2.2.2.2.2 d).1,
      (g.2.2.2.2.2.2 d).2,d,x.1,x.2,(r.observed W.holes ⟨0,0,0⟩).1,ih hu⟩
#print axioms follow_xor
end P2775Temporal.Scan.FinalIntegration
