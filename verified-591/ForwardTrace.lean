import EntryFilter
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

-- A run of the forward loops. The tables contain incoming calls to Row::add
-- before compression. Membership ignores multiplicities and insertion order.
inductive Forward : Prices → List Layer → Nat → Nat → (Nat → Prop) → Prop where
  | last {r I B} : r.terminal=true → Forward I [r] B B
      (fun n => ∃ t c m, I t c ∧ Finish r t m ∧ c+m≤B ∧ c+m≤n)
  | empty {rs B} {I : Prices} : (∀ t c, ¬I t c) → Forward I rs B B (fun _ => False)
  | station {r rs I L B E ans} : Station r → r.canStop≤1 →
      Enumerates (stationStream I B r rs) L → Bounded L →
      Forward (packed L) rs B E ans → Forward I (r::rs) B E ans
  | corridor {cs rs I L B E ans} : cs≠[] → (∀ r∈cs, Plain r) → Boundary rs →
      Enumerates (corridorStream I B cs rs) L → Bounded L →
      Forward (packed L) rs B E ans → Forward I (cs++rs) B E ans
  | shrink {rs I B C E ans} : C<B → Forward (tighten C rs I) rs C E ans →
      Forward I rs B E ans

variable {I : Prices} {B E : Nat} {ans : Nat → Prop}

theorem suffix_order (order : Consecutive i (cs++rs)) : Consecutive (i+cs.length) rs := by
  induction cs generalizing i with
  | nil => simpa using order
  | cons r cs ih =>
    rw [List.cons_append] at order
    have q := ih (consecutive_cons.mp order).2
    rwa [List.length_cons,show i+(cs.length+1)=i+1+cs.length by omega]
#print axioms suffix_order

theorem Forward.limit (f : Forward I rs B E ans) : E≤B := by
  induction f <;> omega
#print axioms Forward.limit

theorem Forward.correct (f : Forward I rs B E ans) (ord : Consecutive i rs) (pos : 0<i)
    (query : n≤E) : ans n ↔ Can I rs n := by
  induction f generalizing i with
  | last last =>
    rw [end_iff last]
    exact ⟨fun ⟨t,c,m,p,g,_,le⟩ => ⟨t,c,m,p,g,le⟩,
      fun ⟨t,c,m,p,g,le⟩ => ⟨t,c,m,p,g,Nat.le_trans le query,le⟩⟩
  | empty no =>
    exact ⟨False.elim,fun ⟨t,c,_,p,_⟩ => no _ _ p⟩
  | station st bit en bound tail ih =>
    have o := (consecutive_cons.mp ord).2
    rw [station_stream st.1 bit] at en
    exact (ih o (by omega) query).trans
      (packed_station st o (by omega) (.inr (Nat.le_trans query tail.limit)) en bound)
  | @corridor cs rs I L B E ans ne plain edge en bound tail ih =>
    have o := suffix_order ord
    have len : 0<cs.length := by cases cs <;> simp_all
    rw [corridor_stream] at en
    exact (ih o (by omega) query).trans
      (packed_corridor pos ord plain ne edge o (by omega)
        (.inr (Nat.le_trans query tail.limit)) en bound)
  | shrink low tail ih =>
    exact (ih ord pos query).trans (adaptive_iff _ (Nat.le_trans query tail.limit))
#print axioms Forward.correct

theorem forward_solves {T : RootedTree} {W : World} (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true)
    {skip : EntryState → Nat → Prop}
    (f : Forward (cheapest (entriesFor T W.robot W.holes B skip))
      (rows T W.robot W.holes) B E ans) (query : n≤E) :
    ans n ↔ SolvesWithin T W (n+T.dep W.robot) :=
  (f.correct (rows_order _ _ _) (by decide) query).trans
    (entries_solves vs ns va ha skip (.inr (Nat.le_trans query f.limit)))
#print axioms forward_solves

theorem finite_bound {L : Table} (ne : rs≠[]) (lt : B<infCost)
    (en : Enumerates (screened rs B I) L) : Bounded L := by
  intro k b h x hx
  have ok := ((en k b h x).mp hx).2.2.2
  have := lower_cut (labelState k b h x) ne
  unfold Under at ok
  omega
#print axioms finite_bound

end Scan
end P2775Temporal
