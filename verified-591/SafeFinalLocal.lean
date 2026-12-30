import SafeFinalActual
import SafeFinalGraph
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local

theorem unsigned_index {i : Int} {len width : Nat} (h : Index i len) (bits : 32 ≤ width) :
    i.toNat < len ∧ (i.toNat:Int)=i ∧ len < 2^width ∧
    i.toNat % (2^width)=i.toNat ∧ Machine len := by
  have p : 4294967296 ≤ 2^width := Nat.pow_le_pow_right (by decide : 0 < 2) bits
  unfold Index at h
  unfold Machine
  exact ⟨by omega,by omega,by omega,Nat.mod_eq_of_lt (by omega),by omega⟩
#print axioms unsigned_index

theorem degree_two {I : InputTree} {W : World} (b : Board I W) (u : Nat) (hu : u<I.n)
    (ne : u≠I.t) (two : (I.g u).length=2) :
    let p := I.tree.par u
    let x := (I.g u)[0]?.getD 0
    let y := (I.g u)[1]?.getD 0
    x ^^^ y < 1024 ∧ x ^^^ y ^^^ p < 1024 ∧ Index (cppNext (I.g u) p) I.n := by
  intro p x y
  have vu := I.valid_iff.mpr hu
  have h : u≠I.tree.root := ne
  have mem : p∈I.g u := (I.adjacency.degree vu h).mem_iff.mpr (.head _)
  have small (v : Nat) (m : v∈I.g u) := Nat.lt_trans (I.edge _ hu _ m).1 b.small
  have mx : x∈I.g u := by
    unfold x; rw [List.getElem?_eq_getElem (by omega : 0 < (I.g u).length)]
    exact List.getElem_mem _
  have my : y∈I.g u := by
    unfold y; rw [List.getElem?_eq_getElem (by omega : 1 < (I.g u).length)]
    exact List.getElem_mem _
  have eq := I.adjacency.cpp_next vu h rfl two
  have next := (I.adjacency.kid vu h (y:=cppNext (I.g u) p)).mp
    (by rw [eq]; exact .head _)
  obtain ⟨a,c⟩ := cpp_xor_bound (small x mx) (small y my) (small p mem)
  exact ⟨a,c,(graph_access I b.small _ (I.valid_iff.mp next.1) false).1⟩
#print axioms degree_two

theorem collect_safe {T : RootedTree} (G : Adj T) (hi : T.vertices.length < 1000)
    (A : Holes) {u k : Nat} (vu : T.valid u) (nu : u≠T.root)
    (room : T.vertices.length<T.dep u+k) :
    (G.collect A k u 1).length ≤ 999 ∧
    ∀ d ∈ G.collect A k u 1, d ≤ 1000 ∧ Machine ((d:Int)+1) := by
  rw [G.collect_spec A 1 vu nu room,List.length_map]
  obtain ⟨nd,mem⟩ := G.dfs_spec vu nu room
  have cap := distinct_length (w:=T.vertices) nd (fun x m => ((mem x).mp m).1)
  refine ⟨Nat.le_trans List.filter_sublist.length_le (by omega),?_⟩
  intro d hd
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hd
  have := dist_size T u x
  unfold Machine; omega
#print axioms collect_safe

theorem row_threshold (k : Nat) (x : Label) (hit : Option Label) (val : x.2 ≤ infCost) :
    cppMin k x hit ≤ infCost ∧ Machine ((cppMin k x hit:Int)+4) := by
  unfold Machine cppMin
  unfold infCost at *
  cases hit <;> dsimp only <;> repeat' first | omega | split
#print axioms row_threshold
end P2775Temporal.Scan.Phys
