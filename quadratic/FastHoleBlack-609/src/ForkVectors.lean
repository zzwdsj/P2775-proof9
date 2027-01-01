import BranchCounts
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

structure Vectors where
  bit : Bool
  yf : List Nat
  yo : List Nat
  gf : List Nat
  go : List Nat

def Adj.vectors (G : Adj T) (A : Holes) (u y : Nat) : Vectors :=
  ⟨A y,ordered (G.sideDepths A y),ordered (G.sideDepths (fun z => !A z) y),
    ordered (G.peerDepths A u y),ordered (G.peerDepths (fun z => !A z) u y)⟩

theorem Adj.vector_eq (G : Adj T) (vu : T.valid u) (nu : u≠T.root)
    (my : y∈G.kids u) (mv : v∈G.kids u) (e : G.signature A y=G.signature A v) :
    G.vectors A u y=G.vectors A u v := by
  simp only [Adj.signature,Prod.mk.injEq] at e
  have free := G.peer_equal vu nu my mv e.1 e.2.2
  have occ := G.peer_equal (A:=fun z => !A z) vu nu my mv (by simp [e.1]) e.2.1
  simp only [Adj.vectors,e.1,e.2.1,e.2.2,free,occ]
#print axioms Adj.vector_eq

def Vectors.y0 (b : Vectors) := b.yf.length+b.bit.toNat
def Vectors.sizeY (b : Vectors) := b.yf.length+b.yo.length+1
def Vectors.sizeG (b : Vectors) := b.gf.length+b.go.length

theorem Adj.vector_counts (G : Adj T) (A : Holes) (vu : T.valid u) (nu : u≠T.root)
    (my : y∈G.kids u) :
    let b := G.vectors A u y
    b.y0=volume T A (limb T u y) ∧ b.gf.length=volume T A (siblings T u y) ∧
    b.sizeY=T.vertices.countP (limb T u y) ∧ b.sizeG=T.vertices.countP (siblings T u y) := by
  obtain ⟨vy,cy⟩ := (G.kid vu nu).mp my
  simp only [Vectors.y0,Vectors.sizeY,Vectors.sizeG,Adj.vectors,ordered,(nearest_perm _ _).length_eq,
    volume_pair T A,G.branch_count _ vy cy,G.peer_count _ vu nu my]
  cases b : A y <;> simp <;> omega
#print axioms Adj.vector_counts

def Vectors.adjust (b : Vectors) (m g : Nat) :=
  let yy := cppAdjust b.yf b.yo (m-1)
  let gg := cppAdjust b.gf b.go g
  (gg.1+yy.1,gg.2,1::yy.2.map (·+1))

theorem Adj.vector_adjust (G : Adj T) (A : Holes) (vu : T.valid u) (nu : u≠T.root)
    (my : y∈G.kids u) (m g : Nat) :
    (G.vectors A u y).adjust m g =
      (adjustPrice T A u y m g,
      (groupChoice T A (siblings T u y) u g).holes.map (T.cutTree.distance u),
      1::(groupChoice T A (interior T u y) y (m-1)).holes.map (fun x => T.cutTree.distance y x+1)) := by
  obtain ⟨vy,cy⟩ := (G.kid vu nu).mp my
  simp only [Vectors.adjust,Adj.vectors,adjust_map (G.inner_perm A vy cy) (G.inner_perm _ vy cy),
    adjust_map (G.peer_perm A vu nu my) (G.peer_perm _ vu nu my),List.map_map,
    Function.comp_def,adjustPrice,groupChoice]
#print axioms Adj.vector_adjust
end Scan
end P2775Temporal
