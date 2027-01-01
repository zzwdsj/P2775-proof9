import StaticEntryClip
import BlackCapBridge

namespace StaticEntryBlackBridge
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open BlackCapBridge

def blackCount (rs ss : List Layer) : Nat :=
  (BlackCapBridge.black rs+BlackCapBridge.black ss).toNat

theorem actual_key_bound {s u t rs ss ps qs}
    (pre : Trace s rs ps u) (post : Trace u ss qs t)
    (hs : Valid s) (ht : Finished t) (hb : s.b≤2) :
    u.a.toNat+u.l.toNat≤2*blackCount rs ss+4 ∧
    u.b.toNat≤2*blackCount rs ss+4 := by
  have hp := BlackCapBridge.actual_prefix pre post hs ht
  obtain ⟨hu,hB1,hP1,hR1,hS1,hN1,hL1,hK1,hb1⟩ :=
    BlackCap.book (BlackCapBridge.exact_trace pre) (BlackCapBridge.valid hs)
  obtain ⟨_,hB2,hP2,hR2,hS2,hN2,hL2,hK2,hb2⟩ :=
    BlackCap.book (BlackCapBridge.exact_trace post) hu
  rw [BlackCapBridge.exact_black pre] at hB1
  rw [BlackCapBridge.exact_black post] at hB2
  change 0≤u.a ∧ 0≤u.l ∧ 0≤u.b at hu
  change u.a+u.l≤2*(BlackCapBridge.black rs+BlackCapBridge.black ss+s.b) ∧
    u.b≤2*(BlackCapBridge.black rs+BlackCapBridge.black ss+s.b) ∧ _ at hp
  unfold blackCount
  omega

theorem leaf_key_bound {s u t rs ss ps qs}
    (pre : Trace s rs ps u) (post : Trace u ss qs t)
    (hs : Valid s) (ht : Finished t) (hb : s.b=0) :
    u.a.toNat+u.l.toNat≤2*blackCount rs ss ∧
    u.b.toNat≤2*blackCount rs ss := by
  have hp := BlackCapBridge.actual_prefix pre post hs ht
  obtain ⟨hu,hB1,hP1,hR1,hS1,hN1,hL1,hK1,hb1⟩ :=
    BlackCap.book (BlackCapBridge.exact_trace pre) (BlackCapBridge.valid hs)
  obtain ⟨_,hB2,hP2,hR2,hS2,hN2,hL2,hK2,hb2⟩ :=
    BlackCap.book (BlackCapBridge.exact_trace post) hu
  rw [BlackCapBridge.exact_black pre] at hB1
  rw [BlackCapBridge.exact_black post] at hB2
  change 0≤u.a ∧ 0≤u.l ∧ 0≤u.b at hu
  change u.a+u.l≤2*(BlackCapBridge.black rs+BlackCapBridge.black ss+s.b) ∧
    u.b≤2*(BlackCapBridge.black rs+BlackCapBridge.black ss+s.b) ∧ _ at hp
  unfold blackCount
  omega

-- Cap on candidate E arrays cannot remove a query along an actual
-- qualifying original AF path. The ambient n bound is the prior
-- physical inventory theorem, not implied for an arbitrary raw trace.
theorem actual_capped_E {s u t rs ss ps qs} (pre : Trace s rs ps u)
    (post : Trace u ss qs t) (hs : Valid s) (ht : Finished t)
    (hb : s.b≤2) (n : Nat) (hn : u.a.toNat+u.l.toNat≤n)
    (inf : Int) (offers : List StaticEntryClip.Entry) :
    let M := min n (2*blackCount rs ss+4)
    StaticEntryClip.answer inf (offers.filterMap (StaticEntryClip.clip M))
      u.a.toNat u.l.toNat u.b.toNat =
    StaticEntryClip.answer inf offers u.a.toNat u.l.toNat u.b.toNat := by
  have h := (actual_key_bound pre post hs ht hb).1
  have hc : u.a.toNat+u.l.toNat≤min n (2*blackCount rs ss+4) := by omega
  exact StaticEntryClip.exact_capped_E _ _ _ _ _ _ hc

theorem leaf_capped_E {s u t rs ss ps qs} (pre : Trace s rs ps u)
    (post : Trace u ss qs t) (hs : Valid s) (ht : Finished t)
    (hb : s.b=0) (n : Nat) (hn : u.a.toNat+u.l.toNat≤n)
    (inf : Int) (offers : List StaticEntryClip.Entry) :
    let M := min n (2*blackCount rs ss)
    StaticEntryClip.answer inf (offers.filterMap (StaticEntryClip.clip M))
      u.a.toNat u.l.toNat u.b.toNat =
    StaticEntryClip.answer inf offers u.a.toNat u.l.toNat u.b.toNat := by
  have h := (leaf_key_bound pre post hs ht hb).1
  have hc : u.a.toNat+u.l.toNat≤min n (2*blackCount rs ss) := by omega
  exact StaticEntryClip.exact_capped_E _ _ _ _ _ _ hc

#print axioms actual_key_bound
#print axioms leaf_key_bound
#print axioms actual_capped_E
#print axioms leaf_capped_E
end StaticEntryBlackBridge

