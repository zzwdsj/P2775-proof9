import SideVisit
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u i x y z n : Nat} {A : Holes}

def cppLayer (g : Nat → List Nat) (line : Nat → Nat) (n D : Nat) (A : Holes) (i : Nat) : Layer :=
  let free := sideArray g line n D i A
  let occ := sideArray g line n D i (fun x => !A x)
  ⟨i,A (line i),ordered free,if i<D ∧ 0<free.length+occ.length then 1 else 0,decide (i=D)⟩

theorem side_congr {g : Nat → List Nat} {line line' : Nat → Nat} {D : Nat}
    (eq : ∀ k, k≤D → line k=line' k) (hi : i≤D) (A : Holes) :
    sideArray g line n D i A=sideArray g line' n D i A := by
  have h : sideRoots g line D i=sideRoots g line' D i := by
    unfold sideRoots
    rw [eq i hi,eq (i-1) (by omega)]
    by_cases a : i<D
    · rw [eq (i+1) a]
    simp [a]
  rw [sideArray,sideArray,h,eq i hi]
#print axioms side_congr

theorem Adj.cpp_layer (G : Adj T) (vs : T.valid s) {line : Nat → Nat}
    (eq : ∀ k, k≤T.dep s → line k=ascent T s k) (hi : i≤T.dep s) (A : Holes) :
    cppLayer G.g line T.vertices.length (T.dep s) A i=row T s A i := by
  let f := sideArray G.g (ascent T s) T.vertices.length (T.dep s) i
  have size (B : Holes) : (f B).length=volume T B (atSide T s i) := by
    rw [volume,List.countP_eq_length_filter]
    simpa using (G.side_perm vs hi B).length_eq
  have sz : (f A).length+(f (fun x => !A x)).length=branchCount T s i := by
    rw [size,size,← volume_pair]; rfl
  unfold cppLayer
  rw [side_congr eq hi,side_congr eq hi,eq i hi]
  dsimp only
  rw [ordered_map (G.side_perm vs hi A),sz]
  rfl
#print axioms Adj.cpp_layer

variable {I : InputTree} {W : World}
def listLine (l : List Nat) (k : Nat) := l[k]?.getD 0

theorem InputTree.found_line (I : InputTree) (hs : s<I.n) {l : List Nat}
    (hit : pathFrom I.g I.n I.t s=.hit l) :
    l.length-1=I.tree.dep s ∧ ∀ k, k≤I.tree.dep s → listLine l k=ascent I.tree s k := by
  rw [I.path_spec hs] at hit
  cases hit
  refine ⟨rfl,fun k h => ?_⟩
  rw [listLine,I.line_at hs h]; rfl
#print axioms InputTree.found_line

theorem InputTree.layer_at (I : InputTree) (hs : s<I.n) {l : List Nat}
    (hit : pathFrom I.g I.n I.t s=.hit l) (hi : i≤l.length-1) (A : Holes) :
    cppLayer I.g (listLine l) I.n (l.length-1) A i=row I.tree s A i := by
  obtain ⟨d,e⟩ := I.found_line hs hit
  rw [d] at hi ⊢
  have a := I.adjacency.cpp_layer (I.valid_iff.mpr hs) e hi A
  rw [show I.tree.vertices.length=I.n from List.length_range] at a
  exact a
#print axioms InputTree.layer_at

theorem Adj.order_independent (G H : Adj T) (vs : T.valid s) (hi : i≤T.dep s) (A : Holes) :
    cppLayer G.g (ascent T s) T.vertices.length (T.dep s) A i=
    cppLayer H.g (ascent T s) T.vertices.length (T.dep s) A i := by
  rw [G.cpp_layer vs (fun _ _ => rfl) hi,H.cpp_layer vs (fun _ _ => rfl) hi]
#print axioms Adj.order_independent
end Scan
end P2775Temporal
