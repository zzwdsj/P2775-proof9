import FriendCppEvents
import FrameRun
namespace P2775Temporal.Scan.Phys
variable {K H n : Nat} {cs rs : List Layer} {L : Calls} {r : Layer}

theorem suffix_size (rs : List Layer) : rs.length≤(rs.map targets).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih => simp only [List.length_cons,List.map_cons,List.sum_cons,targets]; omega
#print axioms suffix_size

def Trial (rs : List Layer) (u : EntryState) (v : Nat) :=
  v+cut u≤50000000 ∧ lower rs u≤2000000 ∧ v+lower rs u<infCost ∧
  fits32 ((v:Int)+lower rs u) ∧ fits32 ((v:Int)+u.a+u.l+u.b.natAbs) ∧
  right u≤999 ∧ left u≤999

theorem trial_ok {u : EntryState} {v : Nat} (hi : n<1000)
    (tk : (rs.map targets).sum<n) (hh : (rs.map holes).sum<n)
    (fit : Fits rs u) (safe : SafePrice n rs u (v+cut u)) : Trial rs u v := by
  have a := safe.2
  have b := Nat.mul_le_mul (show 50*n≤50000 by omega) (show n≤1000 by omega)
  have c := suffix_size rs
  have d := lower_bound_size rs u
  have e : cut u=right u+left u := by unfold cut right left; omega
  unfold Fits at fit
  have f := Nat.mul_le_mul (show rs.length≤1000 by omega) (show cut u≤2000 by omega)
  unfold Trial fits32 infCost
  unfold cut at *
  omega
#print axioms trial_ok

def Before (rs : List Layer) (stream : Prices) :=
  ∀ u c, stream u c → ∃ v, c=v+cut u ∧ Trial rs u v

theorem before_station (h : FrameOK n K H (r::rs) L) (hi : n<1000) (tk : K<n) (hh : H<n)
    (g : Station r) (bit : r.canStop≤1) :
    Before rs (stationStream (pricesOf L) infCost r rs) := by
  intro u c m
  have safe := safe_station h.safe h.env g.1 bit _ _ m
  have a := h.tasks
  have b := h.free
  simp only [List.map_cons,List.sum_cons] at a b
  rw [station_stream g.1 bit] at m
  obtain ⟨⟨t,v,p,_,_,_,e⟩,fit,_⟩ := m
  rw [e] at safe
  exact ⟨_,e,trial_ok hi (by omega) (by omega) fit safe⟩
#print axioms before_station

theorem before_chain (h : FrameOK n K H (cs++rs) L) (hi : n<1000) (tk : K<n) (hh : H<n)
    (pl : ∀ r∈cs, Plain r) (ne : cs≠[]) :
    Before rs (corridorStream (pricesOf L) infCost cs rs) := by
  intro u c m
  have safe := safe_chain h.safe h.env pl ne _ _ m
  have suf (f : Layer → Nat) (l : List Layer) : (rs.map f).sum≤((l++rs).map f).sum := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x xs ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  have a := Nat.lt_of_le_of_lt (suf targets cs) (Nat.lt_of_le_of_lt h.tasks tk)
  have b := Nat.lt_of_le_of_lt (suf holes cs) (Nat.lt_of_le_of_lt h.free hh)
  have fit := m
  rw [corridor_stream] at fit
  obtain ⟨_,_,_,_,_,_,_,_,_,e⟩ := m
  rw [e] at safe
  exact ⟨_,e,trial_ok hi a b fit.2.1 safe⟩
#print axioms before_chain

theorem query_address (h : FrameOK n K H (cs++rs) L) (hi : n<1000) (tk : K<n) (hh : H<n)
    (x : Request) (m : x∈requests cs L) :
    Address (cs.length+1) (2*n+1) (x.1.1.need.toNat+x.2.toNat)
      (min x.1.1.a cs.length) n x.1.1.b ∧ slot n cs x<3*(cs.length+1)*(2*n+1) := by
  have a := suffix_size (cs++rs)
  rw [List.length_append] at a
  have b := h.tasks
  obtain ⟨⟨flow,_⟩,lim⟩ := requests_ok (h.flow tk hh) x m
  have bit (v : Bool) : v.toNat≤1 := by cases v <;> decide
  have := bit x.2
  have := bit x.1.1.need
  exact ⟨address_ok (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),lim⟩
#print axioms query_address
end P2775Temporal.Scan.Phys
