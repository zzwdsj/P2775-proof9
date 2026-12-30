import ArrayIndex
namespace P2775Temporal.Scan
variable {n : Nat} {cs : List Layer} {t : EntryState} {f : Bool}
abbrev FriendCache := Nat → Int
def cacheOK (n : Nat) (cs : List Layer) (c : FriendCache) :=
  ∀ i, c i = -1 ∨ ∃ (t : EntryState) (f : Bool),
    (-(n:Int) ≤ t.b ∧ t.b ≤ (n:Int)) ∧ Mode f t cs ∧
    i = cacheId n cs.length t f.toNat ∧ c i = ↑(bWalk f t cs)

theorem cache_empty (n : Nat) (cs : List Layer) : cacheOK n cs (fun _ => -1) :=
  fun _ => .inl rfl
#print axioms cache_empty

def cacheRead (n : Nat) (cs : List Layer) (t : EntryState) (f enabled : Bool)
    (c : FriendCache) : Int × FriendCache :=
  let i := cacheId n cs.length t f.toNat
  let v : Int := bWalk f t cs
  if enabled then
    if c i < 0 then (v,fun j => if j=i then v else c j)
    else (c i,c)
  else (v,c)

theorem cache_step {c : FriendCache} (ok : cacheOK n cs c)
    (ht : -(n:Int) ≤ t.b ∧ t.b ≤ (n:Int)) (m : Mode f t cs) (enabled : Bool) :
    let out := cacheRead n cs t f enabled c
    cacheId n cs.length t f.toNat < 3*(cs.length+1)*(2*n+1) ∧
    out.1 = ↑(bWalk f t cs) ∧ cacheOK n cs out.2 := by
  have give : f.toNat ≤ t.need.toNat := by
    cases f with
    | false => exact Nat.zero_le _
    | true => rw [(m rfl).1]; exact Nat.le_refl _
  refine ⟨cache_safe ht.1 ht.2 give,?_⟩
  unfold cacheRead
  dsimp only
  split
  · split
    · refine ⟨rfl,?_⟩
      intro j
      by_cases e : j=cacheId n cs.length t f.toNat
      · exact .inr ⟨t,f,ht,m,e,by simp [e]⟩
      · simpa [e] using ok j
    · rename_i ge
      refine ⟨?_,ok⟩
      rcases ok (cacheId n cs.length t f.toNat) with neg|⟨u,g,hu,mu,e,h⟩
      · omega
      · exact h.trans (congrArg Int.ofNat (cache_hit ht hu e m mu).symm)
  · exact ⟨rfl,ok⟩
#print axioms cache_step
end P2775Temporal.Scan
