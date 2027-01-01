import CallLists
namespace P2775Temporal
namespace Scan
abbrev RowKey := Nat × Int × Bool
def keyOf (t : EntryState) : RowKey := (t.a+t.l,t.b,t.need)
def grouped (L : Calls) : Table := fun k b h =>
  (L.filter fun v => keyOf v.1 == (k,b,h)).map fun v => (v.1.a,v.2)

theorem grouped_enum (L : Calls) : Enumerates (pricesOf L) (grouped L) := by
  intro k b h x
  rcases x with ⟨a,c⟩
  simp only [grouped,List.mem_map,List.mem_filter,beq_iff_eq,Prod.mk.injEq,pricesOf]
  constructor
  · rintro ⟨⟨⟨a',l,b',h'⟩,c'⟩,⟨m,e⟩,rfl,rfl⟩
    simp only [keyOf,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact ⟨Nat.le_add_right _ _,by simpa [labelState,Nat.add_sub_cancel_left] using m⟩
  · rintro ⟨le,m⟩
    exact ⟨(labelState k b h (a,c),c),⟨m,by simp [keyOf,labelState,Nat.add_sub_of_le le]⟩,rfl,rfl⟩
#print axioms grouped_enum

def liveKeys : Calls → List RowKey
  | [] => []
  | (t,_)::l => let ks := liveKeys l
                if keyOf t ∈ ks then ks else keyOf t::ks

theorem live_keys (L : Calls) : (liveKeys L).Nodup ∧
    ∀ k, k∈liveKeys L ↔ ∃ t c, (t,c)∈L ∧ keyOf t=k := by
  induction L with
  | nil => simp [liveKeys]
  | cons x l ih =>
    rcases x with ⟨t,c⟩
    rw [liveKeys]
    split
    · rename_i h
      refine ⟨ih.1,fun k => ?_⟩
      constructor
      · intro m
        obtain ⟨u,d,a,b⟩ := (ih.2 _).mp m
        exact ⟨_,_,.tail _ a,b⟩
      · rintro ⟨u,d,m,rfl⟩
        rcases List.mem_cons.mp m with e|m
        · cases e; exact h
        exact (ih.2 _).mpr ⟨_,_,m,rfl⟩
    · rename_i h
      refine ⟨List.nodup_cons.mpr ⟨h,ih.1⟩,fun k => ?_⟩
      rw [List.mem_cons,ih.2]
      constructor
      · rintro (rfl|⟨u,d,m,rfl⟩)
        · exact ⟨_,_,.head _,rfl⟩
        exact ⟨_,_,.tail _ m,rfl⟩
      · rintro ⟨u,d,m,rfl⟩
        rcases List.mem_cons.mp m with e|m
        · cases e; exact .inl rfl
        exact .inr ⟨_,_,m,rfl⟩
#print axioms live_keys
end Scan
end P2775Temporal
