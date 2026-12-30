import FrontStep
namespace P2775Temporal
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs : List Layer} {n : Nat}

theorem Better.cut_eq (b : Better u t) : cut u=cut t := by
  unfold cut
  rw [b.1,b.2.1]
#print axioms Better.cut_eq

theorem Run.before (g : Run t (r::rs) n) (st : Station r)
    (key : Key u t) (mt : Mid t) (mu : Mid u) :
    ∃ m, Run u (r::rs) m ∧ m≤n+4 := by
  cases g with
  | @cons _ _ p _ k h tail =>
    by_cases z : p.stop=0
    · obtain ⟨gu,b,_⟩ := h.upgrade st z key mu.1 (Nat.le_trans (by decide) mt.2)
      refine ⟨_,.cons gu (tail.copy b),?_⟩
      rw [b.cut_eq]
      have := upgrade_fee r z
      omega
    · have one : p.stop=1 := by have := h.bit; omega
      obtain ⟨eq,hb,hn⟩ := key
      have hx := h.use
      have ha := mu.1
      have av := h.available
      have legal : Legal r u p :=
        ⟨by rw [hn]; exact h.debit,h.capacity,h.parking,h.bit,h.last,by omega,h.use,h.release⟩
      have e : out r u p=out r t p := by
        simp [out,one,own,hb,hn]
        omega
      refine ⟨_,.cons legal (by rw [e]; exact tail : Run (out r u p) rs k),?_⟩
      rw [e]; omega
#print axioms Run.before

theorem Legal.after (g : Legal r t p) (st : Station r) (mid : Mid (out r t p))
    (key : Key (out r t p) u) (mu : Mid u) :
    Legal r t (Scan.upgrade p) ∧ (out r t (Scan.upgrade p)).l≤2 ∧
    Better (out r t (Scan.upgrade p)) u ∧ localFee r (Scan.upgrade p)≤localFee r p+4 := by
  have hy := g.release
  have z : p.stop=0 := by
    have h := mid.2
    have := g.bit
    simp only [out] at h
    split at h <;> omega
  have m := mid
  simp [Mid,out,z] at m
  obtain ⟨gu,b,low⟩ := g.upgrade st z (u:=t) ⟨rfl,rfl,rfl⟩ (by omega) (by omega)
  obtain ⟨e,h,n,_⟩ := b
  have eq := e.trans key.1
  have := mu.2
  exact ⟨gu,low,⟨eq,h.trans key.2.1,n.trans key.2.2,by omega⟩,upgrade_fee r z⟩
#print axioms Legal.after

abbrev Label := Nat × Nat

def bucket (k m : Nat) (z : Label) :=
  if z.1<2 then z.1 else if k-z.1<3 then 2+(k-z.1) else 5+(z.2-m)

def Window (k m : Nat) (z : Label) :=
  z.1≤k ∧ (2≤z.1 → 3≤k-z.1 → m≤z.2 ∧ z.2<m+4)

theorem nine {k m : Nat} {L : List Label}
    (ord : L.Pairwise (fun x y => x.1<y.1 ∧ x.2<y.2))
    (win : ∀ z∈L, Window k m z) : L.length≤9 := by
  have nd : (L.map (bucket k m)).Nodup := by
    apply List.pairwise_map.mpr
    apply ord.imp_of_mem
    intro x y hx hy lt
    have a := win _ hx
    have b := win _ hy
    unfold Window at a b
    change bucket k m x ≠ bucket k m y
    unfold bucket
    repeat' first | omega | split
  have sub : L.map (bucket k m) ⊆ List.range 9 := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have a := win _ hz
    unfold Window at a
    rw [List.mem_range]
    unfold bucket
    repeat' first | omega | split
  have le := (split_subset nd List.nodup_range sub).length_eq
  rw [List.length_range,List.length_append,List.length_map] at le
  omega
#print axioms nine
end Scan
end P2775Temporal
