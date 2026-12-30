import RowSearch
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}
variable {es : List Receipt} {e : Receipt} {P : List Pulse} {q : Pulse} {Y : List Nat}

variable {k cap : Nat} {x y z : Label} {L H : List Label}

def expensive (k m : Nat) (y : Label) := decide (2≤y.1 ∧ 3≤k-y.1 ∧ m+4≤y.2)
def eraseBy (k m : Nat) (x y : Label) :=
  decide (y.1≤x.1 ∧ x.2≤y.2) || expensive k m y

def survivors (k m : Nat) (L : List Label) (x : Label) :=
  L.filter fun y => !(eraseBy k m x y)

def place (L : List Label) (x : Label) :=
  (L.filter fun y => decide (y.1<x.1)) ++ x :: (L.filter fun y => decide (x.1≤y.1))

def rowAdd (cap k : Nat) (L : List Label) (x : Label) :=
  if rejected L x then L else
    let m := threshold cap k L x
    if expensive k m x then L else place (survivors k m L x) x

theorem place_mem : y∈place L x ↔ y=x ∨ y∈L := by
  simp only [place,List.mem_append,List.mem_cons,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro (h|h)
    · exact .inr h.1
    · exact h.imp_right And.left
  · rintro (h|h)
    · exact .inr (.inl h)
    · rcases Nat.lt_or_ge y.1 x.1 with lt|ge
      · exact .inl ⟨h,lt⟩
      · exact .inr (.inr ⟨h,ge⟩)
#print axioms place_mem

theorem place_length (L : List Label) (x : Label) : (place L x).length=L.length+1 := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    simp only [place,List.length_append,List.length_cons,List.filter_cons,decide_eq_true_eq] at ih ⊢
    split <;> split <;> (try simp only [List.length_cons]) <;> omega
#print axioms place_length

theorem survives : y∈survivors k m L x ↔
    y∈L ∧ ¬Dominates x y ∧ (Central k y → y.2<m+4) := by
  simp only [survivors,List.mem_filter,Bool.not_eq_true',eraseBy,expensive,
    Bool.or_eq_false_iff,decide_eq_false_iff_not,Dominates,Central]
  simp only [not_and,Nat.not_le]
  constructor
  · rintro ⟨h,nd,ne⟩
    exact ⟨h,nd,fun c => ne c.1 c.2⟩
  · rintro ⟨h,nd,ne⟩
    exact ⟨h,nd,fun a b => ne ⟨a,b⟩⟩
#print axioms survives

theorem Rising.place (ord : Rising L) (acc : rejected L x≠true) (k m : Nat) :
    Rising (Scan.place (survivors k m L x) x) := by
  let S := survivors k m L x
  have inc : Rising S := List.Pairwise.filter _ ord
  have left (y) (h : y∈S) (lt : y.1<x.1) : y.2<x.2 := by
    have nd := (survives.mp h).2.1
    unfold Dominates at nd
    omega
  have right (y) (h : y∈S) (ge : x.1≤y.1) : x.1<y.1 ∧ x.2<y.2 := by
    obtain ⟨mem,nd,_⟩ := survives.mp h
    have no : ¬y.2≤x.2 := fun le => acc (ord.reject.mpr ⟨_,mem,ge,le⟩)
    unfold Dominates at nd
    omega
  apply List.pairwise_append.mpr
  refine ⟨List.Pairwise.filter _ inc,List.pairwise_cons.mpr ⟨?_,List.Pairwise.filter _ inc⟩,?_⟩
  · intro y my
    obtain ⟨h,ge⟩ := List.mem_filter.mp my
    exact right y h (of_decide_eq_true ge)
  · intro y my z mz
    obtain ⟨h,lt⟩ := List.mem_filter.mp my
    have a : y.1<x.1 := of_decide_eq_true lt
    have b := left y h a
    rcases List.mem_cons.mp mz with rfl|mz
    · exact ⟨a,b⟩
    · obtain ⟨hz,ge⟩ := List.mem_filter.mp mz
      have := right _ hz (of_decide_eq_true ge)
      omega
#print axioms Rising.place

structure RowOK (cap k : Nat) (L : List Label) : Prop where
  order : Rising L
  bounds : ∀ z∈L, z.1≤k ∧ z.2≤cap
  window : ∃ m, ∀ z∈L, Window k m z

theorem RowOK.size (g : RowOK cap k L) : L.length≤9 := by
  obtain ⟨_,w⟩ := g.window
  exact nine g.order w
#print axioms RowOK.size

theorem RowOK.insert (g : RowOK cap k L) (valid : x.1≤k ∧ x.2≤cap)
    (acc : rejected L x≠true) (cheap : expensive k (threshold cap k L x) x≠true) :
    let S := survivors k (threshold cap k L x) L x
    RowOK cap k (place S x) ∧ S.length<9 := by
  let m := threshold cap k L x
  let S := survivors k m L x
  have sub (y) (hy : y∈place S x) : y∈x::L :=
    List.mem_cons.mpr ((place_mem.mp hy).imp_right fun h => (survives.mp h).1)
  have valid' : ∀ y∈place S x, y.1≤k ∧ y.2≤cap := by
    intro y hy
    rcases List.mem_cons.mp (sub y hy) with rfl|h
    · exact valid
    · exact g.bounds y h
  have ok : RowOK cap k (place S x) := by
    refine ⟨g.order.place acc _ _,valid',m,?_⟩
    intro y hy
    refine ⟨(valid' _ hy).1,fun lo hi => ⟨(g.order.floor cap k x).1 _ (sub _ hy) ⟨lo,hi⟩,?_⟩⟩
    rcases place_mem.mp hy with rfl|h
    · exact Nat.lt_of_not_ge fun he => cheap (decide_eq_true ⟨lo,hi,he⟩)
    · exact (survives.mp h).2.2 ⟨lo,hi⟩
  have size := ok.size
  rw [place_length] at size
  exact ⟨ok,size⟩
#print axioms RowOK.insert

end Scan
end P2775Temporal
