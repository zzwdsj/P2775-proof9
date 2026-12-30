import FriendFork
import ForkScanCost
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {T : RootedTree} {u v p k : Nat}

def cppNext (g : List Nat) (p : Nat) := g[0]?.getD 0 ^^^ g[1]?.getD 0 ^^^ p

theorem cpp_xor_bound {x y p : Nat} (a : x<1000) (b : y<1000) (c : p<1000) :
    x ^^^ y < 1024 ∧ x ^^^ y ^^^ p < 1024 := by
  have d := Nat.xor_lt_two_pow (n:=10) (x:=x) (y:=y) (by omega) (by omega)
  exact ⟨d,Nat.xor_lt_two_pow d (by omega)⟩
#print axioms cpp_xor_bound

theorem Adj.cpp_next (G : Adj T) (vu : T.valid u) (nu : u≠T.root)
    (par : T.par u=p) (two : (G.g u).length=2) :
    G.kids u=[cppNext (G.g u) p] := by
  subst p
  have mem : T.par u∈G.g u := (G.degree vu nu).mem_iff.mpr (.head _)
  have nd := G.nd u vu
  unfold Adj.kids
  generalize G.g u=l at two mem nd ⊢
  match l with
  | [x,y] =>
    simp only [List.nodup_cons,List.mem_singleton] at nd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with a|a
    · subst x
      simp [cppNext,Ne.symm nd.1,Nat.xor_comm (T.par u) y,Nat.xor_assoc,Nat.xor_self]
    · subst y
      simp [cppNext,nd.1,Nat.xor_assoc,Nat.xor_self]
  | [] | [_] | _::_::_::_ => simp at two
#print axioms Adj.cpp_next

-- Fuel is a termination measure. At a leaf the fork call is skipped.
def Adj.cppLocate (G : Adj T) : Nat → List Nat → Nat → Nat → FriendFork T
  | 0,l,_,u => ⟨l,u,[]⟩
  | k+1,l,p,u =>
    if (G.g u).length=2 then G.cppLocate k (l++[u]) u (cppNext (G.g u) p)
    else ⟨l,u,if (G.g u).length<3 then [] else (G.g u).filter (· != p)⟩

theorem Adj.cpp_locate (G : Adj T) (vu : T.valid u) (nu : u≠T.root)
    (par : T.par u=p) (fuel : T.vertices.length<T.dep u+k) (l : List Nat) :
    let z := G.cppLocate k l p u
    z=G.firstFork k l u ∧ (z.node,z.ys)=G.locate k u ∧ (G.g z.node).length≠2 := by
  induction k generalizing l u p with
  | zero =>
    have := depth_size vu
    omega
  | succ k ih =>
    dsimp only
    rw [Adj.cppLocate,Adj.firstFork,Adj.locate]
    split
    · rename_i two
      have e := G.cpp_next vu nu par two
      obtain ⟨vv,nv,pv⟩ := (G.kid vu nu (y:=cppNext (G.g u) p)).mp (by simp [e])
      have dep := T.depth_step _ vv nv
      rw [pv] at dep
      rw [e]
      exact ih vv nv pv (by omega) _
    · rename_i ne
      have len := (G.degree vu nu).length_eq
      rw [List.length_cons] at len
      rw [← par,← show G.kids u=(G.g u).filter (· != T.par u) from rfl]
      cases e : G.kids u with
      | nil =>
        rw [e,List.length_nil] at len
        simp [show (G.g u).length<3 by omega,ne]
      | cons a xs =>
        rw [e,List.length_cons] at len
        cases xs with
        | nil => simp at len; omega
        | cons b ys =>
          rw [List.length_cons] at len
          simp [show ¬(G.g u).length<3 by omega,ne]
#print axioms Adj.cpp_locate

def Adj.cppDeep (G : Adj T) (s : Nat) : List Seed :=
  (G.kids s).flatMap fun u =>
    let z := G.cppLocate (T.vertices.length+1-T.dep u) [] s u
    z.ys.map (.deep z.path z.node)

theorem Adj.cpp_deep (G : Adj T) {s : Nat} (vs : T.valid s) (ns : s≠T.root) :
    G.cppDeep s=G.deepSeeds s := by
  unfold Adj.cppDeep Adj.deepSeeds
  apply congrArg List.flatten
  apply List.map_congr_left
  intro u m
  obtain ⟨vu,nu,par⟩ := (G.kid vs ns).mp m
  dsimp only
  rw [(G.cpp_locate (k:=T.vertices.length+1-T.dep u) vu nu par (by omega) []).1,
      G.follow_eq]
#print axioms Adj.cpp_deep
end Scan
end P2775Temporal
