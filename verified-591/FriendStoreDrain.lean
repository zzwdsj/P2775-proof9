import FriendStoreSave
namespace P2775Temporal.Scan.Phys
variable {K H : Nat} {s : Store} {b : Buf} {L M : Calls}
def dump (v : Mem) : Nat → Nat → Option (List Label)
  | _,0 => some []
  | i,n+1 => if i<9 then do
      let x ← v i
      let xs ← dump v (i+1) n
      some (x::xs)
    else none

theorem dump_ok {v : Mem} {i : Nat} {l : List Label} (h : Span v i l) :
    dump v i l.length=some l := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [Span] at h
    simp [dump,h.1,h.2.1,ih h.2.2]
#print axioms dump_ok

def pack (k : RowKey) (l : List Label) : Calls :=
  l.map fun x => (labelState k.1 k.2.1 k.2.2 x,x.2)
def emit (b : Buf) : Nat → List RowKey → Option Calls
  | _,[] => some []
  | i,k::ks => do
    let l ← dump (b i).v 0 (b i).sz
    let t ← emit b (i+1) ks
    some (pack k l ++ t)

theorem emit_ok (idx : IndexOK K H s) (model : Models b s)
    (ks : List RowKey) (i : Nat)
    (atKey : ∀ a k, ks[a]?=some k → s.keys[i+a]?=some k) :
    emit b i ks=some (ks.flatMap fun k => pack k (s.read (keyId K H k))) := by
  induction ks generalizing i with
  | nil => rfl
  | cons k ks ih =>
    have here : s.keys[i]?=some k := atKey 0 k rfl
    have loc := (idx (keyId K H k) i).mpr ⟨k,here,rfl⟩
    have tail := ih (i+1) (by
      intro a q eq
      rw [show i+1+a=i+(a+1) by omega]
      exact atKey (a+1) q eq)
    have rd : s.read (keyId K H k)=s.data i := by simp [Store.read,loc]
    rw [emit,List.flatMap_cons,rd,(model i).1,dump_ok (model i).2,tail]
    rfl
#print axioms emit_ok

-- The control fields keys/loc are shared with storeAdd. Every row update
-- in this trace must succeed on the physical slots of the preceding buffer.
inductive Writes (init : Option Label) (K H : Nat) : Calls → Store → Buf → Prop where
  | start : Writes init K H [] blank (fun _ => emptyRow init)
  | push {l s b x w} : Writes init K H l s b →
      (∀ i, s.loc (keyId K H (keyOf x.1))=some i → i<s.keys.length) →
      save init K H s.loc s.keys.length b x=some w →
      Writes init K H (l++[x]) (storeAdd K H s x) w

theorem writes_ok {init : Option Label} (history : Writes init K H L s b)
    (st : Stored K H s L) (model : Models b s) (range : InRange K H M)
    (safe : ∀ z∈L++M, z.2≤infCost) :
    let out := M.foldl (storeAdd K H) s
    ∃ w, Writes init K H (L++M) out w ∧ Models w out ∧ Stored K H out (L++M) := by
  induction M generalizing L s b with
  | nil => simp only [List.append_nil,List.foldl_nil]; exact ⟨b,history,model,st⟩
  | cons x xs ih =>
    obtain ⟨bound,w,run,rep,next⟩ := save_ok init st model (x:=x) (range x (.head _))
      (fun _ m => safe _ (List.mem_append_left _ m)) (safe _ (List.mem_append_right _ (.head _)))
    have recu := ih (.push history bound run) next rep (fun _ m => range _ (.tail _ m))
      (by simpa using safe)
    simpa using recu
#print axioms writes_ok

theorem drain_ok (init : Option Label) (range : InRange K H L)
    (safe : ∀ z∈L, z.2≤infCost) :
    let out := L.foldl (storeAdd K H) blank
    ∃ w, Writes init K H L out w ∧ Models w out ∧
      emit w 0 out.keys=some (switchRow L) ∧ clearLoc K H out.loc out.keys=blank.loc := by
  intro out
  have st : Stored K H blank [] := stored_fold (L:=[]) (by simp [InRange])
  obtain ⟨w,wr,rep,_⟩ := writes_ok (init:=init) .start st (fun _ => ⟨rfl,trivial⟩)
    range (by simpa using safe)
  have ok := stored_fold range
  refine ⟨w,wr,rep,?_,clear_all ok.1⟩
  rw [← emit_spec ok]
  exact emit_ok ok.1 rep out.keys 0 (by intro a k h; rw [Nat.zero_add]; exact h)
#print axioms drain_ok
end P2775Temporal.Scan.Phys
