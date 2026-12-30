import CorridorCppFirst
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {i u first : Nat} {cs : List Layer} {t s : EntryState} {f : Bool} {r : Layer}

-- i,t,first and f are frozen, u and s advance together.
structure CppCursor (i u first : Nat) (t s : EntryState) (f : Bool) (cs : List Layer) : Prop where
  pos : 0<i
  past : i≤u
  order : Consecutive u cs
  ready : s.a=t.a-(u-i)
  virtual : u=1 → s.need=t.need
  donor : f=true → (s.need=true ∧ first=cppFirst u cs ∧ cs.any Layer.realHole=true) ∨
                     (s.need=false ∧ first<u)

theorem cpp_cursor (h : 0<i) (o : Consecutive i cs) (m : Mode f t cs) :
    CppCursor i i (cppFirst i cs) t t f cs :=
  ⟨h,Nat.le_refl _,o,by simp,fun _ => rfl,
    fun e => .inl ⟨(m e).1,rfl,(m e).2⟩⟩
#print axioms cpp_cursor

theorem CppCursor.debit (h : CppCursor i u first t s f (r::cs)) :
    (if f=true ∧ u=first then 1 else 0 : Nat)=takeReal f r s := by
  cases f with
  | false => simp [takeReal]
  | true =>
    rcases h.donor rfl with ⟨a,b,_⟩|⟨a,b⟩
    · cases e : r.realHole with
      | true => simp [takeReal,a,b,cppFirst,e]
      | false =>
        have le := (cpp_first (consecutive_cons.mp h.order).2).1
        simp [cppFirst,e] at b
        simp [takeReal,e,show u≠first by omega]
    · simp [takeReal,a,show u≠first by omega]
#print axioms CppCursor.debit

theorem CppCursor.next (h : CppCursor i u first t s f (r::cs)) :
    CppCursor i (u+1) first t (flowNext f r s) f cs := by
  have shape := flow_shape f r s
  have a := h.pos
  have b := h.past
  refine ⟨a,by omega,(consecutive_cons.mp h.order).2,?_,by intro; omega,?_⟩
  · rw [shape.1,h.ready]; omega
  intro e
  rcases h.donor e with ⟨need,loc,ex⟩|⟨need,loc⟩
  · cases hr : r.realHole with
    | true =>
      right
      simp [cppFirst,hr] at loc
      exact ⟨by simp [flowNext,walkNext,out,walkPick,takeReal,e,need,hr],by omega⟩
    | false =>
      left
      exact ⟨by simp [flowNext,walkNext,out,walkPick,takeReal,need,hr],
        by simpa [cppFirst,hr] using loc,by simpa [hr] using ex⟩
  · right
    exact ⟨by simp [flowNext,walkNext,out,need],by omega⟩
#print axioms CppCursor.next

def cppCenter (u first : Nat) (t : EntryState) (f : Bool) (r : Layer) : Int :=
  (if r.realHole=true ∨ (u=1 ∧ t.need=true) then 1 else 0) -
    ((if f=true ∧ u=first then 1 else 0 : Nat) : Int)

def cppDelta (i u first : Nat) (t : EntryState) (f : Bool) (r : Layer) : Int :=
  cppCenter u first t f r - 1 + (if u-i<t.a then 1 else 0)

theorem CppCursor.center (h : CppCursor i u first t s f (r::cs)) :
    cppCenter u first t f r=(r.realHole.toNat:Int)+bonus r s-takeReal f r s ∧
    0≤cppCenter u first t f r ∧ cppCenter u first t f r≤1 := by
  have need : (u=1 ∧ t.need=true) ↔ (u=1 ∧ s.need=true) := by
    by_cases e : u=1
    · rw [h.virtual e]
    simp [e]
  unfold cppCenter
  simp only [h.debit,need]
  have idx := (consecutive_cons.mp h.order).1
  cases hr : r.realHole <;> cases hn : s.need <;> cases f <;>
    simp [bonus,idx,hr,hn,takeReal] <;> split <;> decide
#print axioms CppCursor.center

theorem CppCursor.step (h : CppCursor i u first t s f (r::cs)) :
    s.b+cppDelta i u first t f r=(flowNext f r s).b ∧
    -1≤cppDelta i u first t f r ∧ cppDelta i u first t f r≤1 := by
  have a := h.ready
  obtain ⟨c,d,e⟩ := h.center
  rw [(flow_shape f r s).2.2.1]
  unfold cppDelta
  split <;> omega
#print axioms CppCursor.step

-- The last difference is a ghost update only, used to check B.
def cppDeltas (i first : Nat) (t : EntryState) (f : Bool) : Nat → List Layer → List Int
  | _,[] => []
  | u,r::cs => cppDelta i u first t f r :: cppDeltas i first t f (u+1) cs

def flowDeltas (f : Bool) (s : EntryState) : List Layer → List Int
  | [] => []
  | r::cs =>
    let v := flowNext f r s
    (v.b-s.b)::flowDeltas f v cs

theorem CppCursor.deltas (h : CppCursor i u first t s f cs) :
    cppDeltas i first t f u cs=flowDeltas f s cs ∧
    (cppDeltas i first t f u cs).length=cs.length ∧
    ∀ x∈cppDeltas i first t f u cs, -1≤x ∧ x≤1 := by
  induction cs generalizing u s with
  | nil => simp [cppDeltas,flowDeltas]
  | cons r cs ih =>
    obtain ⟨q,lo,hi⟩ := h.step
    obtain ⟨eq,len,bd⟩ := ih h.next
    simp only [cppDeltas,flowDeltas,List.length_cons,len]
    refine ⟨?_,trivial,?_⟩
    · rw [eq,show cppDelta i u first t f r=(flowNext f r s).b-s.b by omega]
    intro x m
    rcases List.mem_cons.mp m with e|m
    · exact e.symm ▸ And.intro lo hi
    exact bd x m
#print axioms CppCursor.deltas
end Scan
end P2775Temporal
