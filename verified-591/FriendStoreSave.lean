import FriendStoreAdd
namespace P2775Temporal.Scan.Phys
abbrev Buf := Nat → Row
def emptyRow (init : Option Label) : Row := ⟨0,fun _ => init⟩
def Models (b : Buf) (s : Store) := ∀ i, Rep (b i) (s.data i)
def save (init : Option Label) (K H : Nat) (loc : Nat → Option Nat) (size : Nat)
    (b : Buf) (x : EntryState × Nat) : Option Buf := do
  let q := keyOf x.1
  let pos := loc (keyId K H q)
  let j := pos.getD size
  let r := if pos.isNone then emptyRow init else b j
  let out ← add r q.1 (x.1.a,x.2)
  some (fun a => if a=j then out else b a)

variable {s : Store} {K H : Nat} {b : Buf} {L : Calls} {x : EntryState × Nat}
theorem old_ok (st : Stored K H s L) (range : KeyRange K H (keyOf x.1))
    (safe : ∀ z∈L, z.2≤infCost) :
    RowOK infCost (keyOf x.1).1 (s.read (keyId K H (keyOf x.1))) := by
  rw [st.2.2.2 _ range]
  have bd : Bounded (grouped L) := by
    intro k v h y m
    exact safe _ ((grouped_enum L k v h y).mp m).2
  have nil : RowOK infCost (keyOf x.1).1 [] := ⟨.nil,by simp,0,by simp⟩
  exact (nil.stream (row_valid bd _ _ _)).1
#print axioms old_ok

theorem save_ok (init : Option Label) (st : Stored K H s L) (model : Models b s)
    (range : KeyRange K H (keyOf x.1)) (safe : ∀ z∈L, z.2≤infCost) (price : x.2≤infCost) :
    let pos := s.loc (keyId K H (keyOf x.1))
    (∀ i, pos=some i → i<s.keys.length) ∧
    ∃ b', save init K H s.loc s.keys.length b x=some b' ∧
      Models b' (storeAdd K H s x) ∧ Stored K H (storeAdd K H s x) (L++[x]) := by
  intro pos
  let q := keyOf x.1
  let j := pos.getD s.keys.length
  let r := if pos.isNone then emptyRow init else b j
  have rep : Rep r (s.read (keyId K H q)) := by
    unfold Store.read
    change Rep r (match pos with | none => [] | some a => s.data a)
    unfold r j
    cases pos with
    | none => exact ⟨rfl,trivial⟩
    | some a => exact model a
  obtain ⟨w,e,hw,_⟩ := add_ok rep (old_ok (x:=x) st range safe)
    (x:=(x.1.a,x.2)) ⟨Nat.le_add_right _ _,price⟩
  constructor
  · intro i h
    obtain ⟨_,a,_⟩ := (st.1 _ _).mp h
    exact (List.getElem?_eq_some_iff.mp a).1
  refine ⟨fun a => if a=j then w else b a,?_,?_,stored_add st _ _ range⟩
  · unfold save
    dsimp only
    change (do let out ← add r q.1 (x.1.a,x.2); some (fun a => if a=j then out else b a))=_
    rw [e]; rfl
  · intro i
    change Rep (if i=j then w else b i)
      (if i=j then rowAdd infCost q.1 (s.read (keyId K H q)) (x.1.a,x.2) else s.data i)
    split
    · exact hw
    · exact model i
#print axioms save_ok
end P2775Temporal.Scan.Phys
