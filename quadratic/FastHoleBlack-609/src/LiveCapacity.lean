import AdvanceCalls
namespace P2775Temporal
namespace Scan
def keyId (K H : Nat) (q : RowKey) :=
  addr (K+1) (K+H+1) q.2.2.toNat q.1 (q.2.1+H).toNat

theorem live_capacity {L : Calls} {rs : List Layer} {n : Nat}
    (tk : (rs.map targets).sum<n) (hh : (rs.map holes).sum<n)
    (fit : ∀ t c, pricesOf L t c → Fits rs t) :
    (liveKeys L.reverse).length≤4*(n*n) := by
  let K := (rs.map targets).sum
  let H := (rs.map holes).sum
  let ks := liveKeys L.reverse
  have rep (q) (m : q∈ks) : ∃ t, Fits rs t ∧ keyOf t=q := by
    obtain ⟨t,c,h,e⟩ := ((live_keys _).2 q).mp m
    exact ⟨t,fit _ c (List.mem_reverse.mp h),e⟩
  have nd : (ks.map (keyId K H)).Nodup := by
    apply List.pairwise_map.mpr
    have aux (l : List RowKey) (sub : l ⊆ ks) (nd : l.Nodup) :
        l.Pairwise (fun x y => keyId K H x ≠ keyId K H y) := by
      induction l with
      | nil => exact .nil
      | cons x l ih =>
        obtain ⟨no,nl⟩ := List.nodup_cons.mp nd
        refine .cons ?_ (ih (fun _ m => sub (.tail _ m)) nl)
        intro y my e
        obtain ⟨t,ft,rfl⟩ := rep x (sub (.head _))
        obtain ⟨u,fu,rfl⟩ := rep y (sub (.tail _ my))
        have a := where_safe ft (Nat.le_refl K) (Nat.le_refl H)
        have b := where_safe fu (Nat.le_refl K) (Nat.le_refl H)
        obtain ⟨ek,eb,eh⟩ := where_key (t:=t) (u:=u) K H (by omega) (by omega) e
        exact no (by simpa only [keyOf,ek,eb,eh] using my)
    exact aux ks (fun _ m => m) (live_keys _).1
  have sub : ks.map (keyId K H) ⊆ List.range (2*(K+1)*(K+H+1)) := by
    intro z mz
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp mz
    obtain ⟨t,h,rfl⟩ := rep q m
    exact List.mem_range.mpr (where_safe h (Nat.le_refl K) (Nat.le_refl H)).2.2.2
  have bound := distinct_length nd sub
  rw [List.length_map,List.length_range] at bound
  exact Nat.le_trans bound (cells (by omega) tk hh (Nat.le_refl _) (Nat.le_refl _)).1
#print axioms live_capacity
end Scan
end P2775Temporal
