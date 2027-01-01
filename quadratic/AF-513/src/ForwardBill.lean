import RebateBound
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}
variable {es : List Receipt} {e : Receipt} {P : List Pulse} {q : Pulse} {Y : List Nat}

theorem Layout.limit_sum (L : Layout T s A) (I : List Nat) (nd : I.Nodup) :
    (I.map L.limit).sum=weight (radial T s) (I.flatMap (binAt T s L.X))+
      (if L.j∈I then L.d else 0) := by
  induction I with
  | nil => simp [weight]
  | cons i I ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih tail,List.flatMap_cons,weight_append,Layout.limit]
    by_cases eq : i=L.j
    · subst i
      rw [if_pos rfl,if_neg no,if_pos (.head _)]
      omega
    · simp only [if_neg eq,List.mem_cons,or_iff_right (Ne.symm eq)]
      omega
#print axioms Layout.limit_sum

theorem Layout.raw_bound (L : Layout T s A)
    (g : Replay T s A L.entry (rows T s A) es n) (fit : ∀ e∈es, L.Fit e) :
    (es.map fun e => raw e.layer e.pick).sum≤weight (radial T s) L.X+L.d := by
  have le (Z : List Receipt) (h : ∀ e∈Z, L.Fit e) :
      (Z.map fun e => raw e.layer e.pick).sum ≤
        ((Z.map fun e => e.layer.idx).map L.limit).sum := by
    induction Z with
    | nil => exact Nat.le_refl _
    | cons e Z ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (h _ (.head _)).price (ih fun _ m => h _ (.tail _ m))
  have sum := le es fit
  rw [g.indices,L.limit_sum _ List.nodup_range'] at sum
  have price : weight (radial T s) L.X =
      weight (radial T s) ((List.range' 1 (T.dep s)).flatMap (binAt T s L.X)) :=
    weight_perm (bin_perm L.vs L.axes.1 L.nd) _
  rw [price]
  split at sum <;> omega
#print axioms Layout.raw_bound

theorem tips_lower (link : es.map receiptKey=P.map pulseKey)
    (bound : ∀ q∈P, (if q.emit.length=2 then 1 else 0)≤weight (radial T s) q.emit) :
    tips es≤weight (radial T s) (P.flatMap Pulse.emit) := by
  induction es generalizing P with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    cases P with
    | nil => simp at link
    | cons q P =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at link
      have eq : e.pick.y=q.emit.length := congrArg (fun a => a.2.2.2) link.1
      rw [List.flatMap_cons,weight_append]
      have tail := ih link.2 (fun r m => bound _ (.tail _ m))
      simp only [tips,List.map_cons,List.sum_cons,eq] at tail ⊢
      exact Nat.add_le_add (bound _ (.head _)) tail
#print axioms tips_lower

theorem Layout.bill (L : Layout T s A) (g : Replay T s A L.entry (rows T s A) es n)
    (link : es.map receiptKey=L.P.map pulseKey) (fit : ∀ e∈es, L.Fit e) :
    n+2*saved es ≤ L.d+2*L.Q.length+
      estimate T s L.X (List.replicate L.entry.b.natAbs (T.par s)++L.Y)+
      releaseBill T s L.P L.entry.a L.entry.l := by
  obtain ⟨hx,hy,hu,hv⟩ := L.axes
  have price := (g.priced L.vs L.ns L.neg hx hy hu hv (fun _ m => (fit _ m).aligned)).2.2
  have rawLe := L.raw_bound g fit
  have parksEq := (g.park_count link).trans L.sch.toCalendar.park_count
  have tipLe : tips es≤weight (radial T s) (L.P.flatMap Pulse.emit) := by
    apply tips_lower link
    intro q mq
    have mem : q.idx∈List.range' 1 (T.dep s) := by
      rw [← L.indices]
      exact List.mem_map.mpr ⟨_,mq,rfl⟩
    have hi := (List.mem_range'_1.mp mem).2
    exact (L.sch.row_bounds L.vs mq (by omega) (L.stops _ mq)).2.2
  have bill := receipt_bill es
  have dem := L.sch.demand L.vs
  rw [releaseBill,estimate,estimate,zero_anchor L.vs L.ns,zero_anchor L.vs L.ns]
  omega
#print axioms Layout.bill

end Scan
end P2775Temporal
