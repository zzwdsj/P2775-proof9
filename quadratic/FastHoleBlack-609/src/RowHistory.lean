import OnlineRow
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}
variable {es : List Receipt} {e : Receipt} {P : List Pulse} {q : Pulse} {Y : List Nat}

variable {k cap : Nat} {x y z : Label} {L H : List Label}

def Keeps (k : Nat) (L H : List Label) := ∀ x∈H, ∃ y∈L, Represents k y x

theorem Represents.self (k : Nat) (x : Label) : Represents k x x :=
  .inl ⟨Nat.le_refl _,Nat.le_refl _⟩
#print axioms Represents.self

theorem Keeps.trans {J : List Label} (g : Keeps k L H) (h : Keeps k H J) :
    Keeps k L J := by
  intro x hx
  obtain ⟨y,my,r⟩ := h _ hx
  obtain ⟨z,mz,s⟩ := g _ my
  exact ⟨_,mz,s.trans r⟩
#print axioms Keeps.trans

theorem RowOK.cheap_witness (g : RowOK cap k L) (valid : x.1≤k ∧ x.2≤cap)
    (hy : y∈x::L) (high : expensive k (threshold cap k L x) y=true) :
    ∃ z∈x::L, Central k z ∧ z.2=threshold cap k L x ∧ Represents k z y := by
  have cost : y.2≤cap := by
    rcases List.mem_cons.mp hy with rfl|h
    · exact valid.2
    · exact (g.bounds _ h).2
  obtain ⟨lo,hi,le⟩ := of_decide_eq_true high
  rcases (g.order.floor cap k x).2 with eq|⟨z,mz,c,eq⟩
  · omega
  · exact ⟨_,mz,c,eq,.inr ⟨⟨lo,hi⟩,c.1,by omega⟩⟩
#print axioms RowOK.cheap_witness

theorem RowOK.add (g : RowOK cap k L) (valid : x.1≤k ∧ x.2≤cap) :
    RowOK cap k (rowAdd cap k L x) ∧ rowAdd cap k L x ⊆ x::L ∧
    Keeps k (rowAdd cap k L x) (x::L) := by
  have skip (r : ∃ y∈L, Represents k y x) :
      RowOK cap k L ∧ L ⊆ x::L ∧ Keeps k L (x::L) := by
    refine ⟨g,fun _ h => .tail _ h,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact r
    · exact ⟨_,m,Represents.self _ _⟩
  unfold rowAdd
  split
  · rename_i no
    obtain ⟨y,m,d⟩ := g.order.reject.mp no
    exact skip ⟨_,m,.inl d⟩
  rename_i acc
  dsimp only
  split
  · rename_i high
    obtain ⟨z,mz,_,eq,r⟩ := g.cheap_witness valid (.head _) high
    rcases List.mem_cons.mp mz with rfl|mz
    · have := (of_decide_eq_true high).2.2
      omega
    · exact skip ⟨_,mz,r⟩
  rename_i cheap
  let m := threshold cap k L x
  let S := place (survivors k m L x) x
  have mx : x∈S := place_mem.mpr (.inl rfl)
  have keep (y) (hy : y∈x::L) (low : Central k y → y.2<m+4) :
      ∃ z∈S, Represents k z y := by
    rcases List.mem_cons.mp hy with rfl|h
    · exact ⟨_,mx,Represents.self _ _⟩
    by_cases d : Dominates x y
    · exact ⟨_,mx,.inl d⟩
    · exact ⟨_,place_mem.mpr (.inr (survives.mpr ⟨h,d,low⟩)),Represents.self _ _⟩
  refine ⟨(g.insert valid acc cheap).1,?_,?_⟩
  · intro y hy
    exact List.mem_cons.mpr ((place_mem.mp hy).imp_right fun h => (survives.mp h).1)
  · intro y hy
    by_cases high : expensive k m y=true
    · obtain ⟨z,mz,_,eq,r⟩ := g.cheap_witness valid hy high
      obtain ⟨w,mw,s⟩ := keep z mz (fun _ => by change z.2=m at eq; omega)
      exact ⟨_,mw,s.trans r⟩
    · exact keep _ hy fun c => Nat.lt_of_not_ge fun le => high (decide_eq_true ⟨c.1,c.2,le⟩)
#print axioms RowOK.add

def compress (cap k : Nat) (H : List Label) := H.foldl (rowAdd cap k) []

theorem RowOK.stream (g : RowOK cap k L) (valid : ∀ x∈H, x.1≤k ∧ x.2≤cap) :
    let S := H.foldl (rowAdd cap k) L
    RowOK cap k S ∧ S ⊆ L++H ∧ Keeps k S (L++H) := by
  induction H generalizing L with
  | nil =>
    simp only [List.foldl_nil,List.append_nil]
    exact ⟨g,fun _ m => m,fun x m => ⟨_,m,Represents.self _ _⟩⟩
  | cons x H ih =>
    obtain ⟨ok,sub,keep⟩ := g.add (valid x (.head _))
    obtain ⟨s,h,r⟩ := ih ok (fun y m => valid _ (.tail _ m))
    refine ⟨s,?_,r.trans ?_⟩
    · intro z mz
      rcases List.mem_append.mp (h mz) with m|m
      · rcases List.mem_cons.mp (sub m) with rfl|m
        · exact List.mem_append_right _ (.head _)
        · exact List.mem_append_left _ m
      · exact List.mem_append_right _ (.tail _ m)
    · intro y my
      by_cases b : y∈H
      · exact ⟨_,List.mem_append_right _ b,Represents.self _ _⟩
      have m : y∈x::L := by
        rcases List.mem_append.mp my with h|h
        · exact .tail _ h
        · rw [(List.mem_cons.mp h).resolve_right b]; exact .head _
      obtain ⟨z,mz,rep⟩ := keep _ m
      exact ⟨_,List.mem_append_left _ mz,rep⟩
#print axioms RowOK.stream

theorem compress_spec (valid : ∀ x∈H, x.1≤k ∧ x.2≤cap) :
    (compress cap k H).length≤9 ∧ compress cap k H ⊆ H ∧ Keeps k (compress cap k H) H := by
  have init : RowOK cap k [] := ⟨.nil,by simp,0,by simp⟩
  obtain ⟨ok,sub,rep⟩ := init.stream valid
  exact ⟨ok.size,sub,rep⟩
#print axioms compress_spec

end Scan
end P2775Temporal
