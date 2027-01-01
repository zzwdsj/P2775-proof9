import LocalBill
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

variable {es : List Receipt} {P : List Pulse} {Y : List Nat}

theorem Calendar.park_count (cal : Calendar T s Q P) :
    (P.filter fun q => decide (q.stop=1)).length=Q.length := by
  let stops := P.filter fun q => decide (q.stop=1)
  have n : (stops.map Pulse.idx).Nodup :=
    List.pairwise_map.mpr ((cal.ordered.1.sublist List.filter_sublist).imp fun h => Nat.ne_of_lt h)
  have m : (layers Q).Nodup :=
    List.pairwise_map.mpr (cal.good.2.imp fun h => Nat.ne_of_lt h)
  have p : (stops.map Pulse.idx).Perm (layers Q) := by
    apply same_points n m
    intro i
    rw [cal.sync i]
    simp only [stops,List.mem_map,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun ⟨q,⟨a,b⟩,e⟩ => ⟨q,a,b,e⟩,fun ⟨q,a,b,e⟩ => ⟨q,⟨a,b⟩,e⟩⟩
  simpa only [stops,layers,List.length_map] using p.length_eq
#print axioms Calendar.park_count

theorem Replay.park_count (g : Replay T s A t rs es n)
    (link : es.map receiptKey=P.map pulseKey) :
    parks es=(P.filter fun q => decide (q.stop=1)).length := by
  induction g generalizing P with
  | nil =>
    have p : P=[] := by simpa using link.symm
    rw [p]; rfl
  | @cons t e rs es n leg _ _ ih =>
    cases P with
    | nil => simp at link
    | cons q P =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at link
      have eq : e.pick.stop=q.stop := congrArg (fun a => a.2.1) link.1
      have r := ih link.2
      have bit := leg.bit
      simp only [parks,List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq] at r ⊢
      split <;> (try simp only [List.length_cons]) <;> omega
#print axioms Replay.park_count

theorem constant_weight {f : Nat → Nat} {L : List Nat} (h : ∀ x∈L, f x=m) :
    weight f L=L.length*m := by
  induction L with
  | nil => simp [weight]
  | cons x L ih =>
    have r := ih (fun z m => h z (.tail _ m))
    simp only [weight,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at r ⊢
    rw [h x (.head _),r,Nat.add_comm]
#print axioms constant_weight

theorem Schedule.demand (h : Schedule T s Q P Y) (vs : T.valid s) :
    weight (radial T s) Y+weight (radial T s) (P.flatMap Pulse.use)=Q.length := by
  have p := same_points h.cover.1 (taskVertices_nodup (ascent_spine vs) h.good) h.cover.2
  have e : weight (radial T s) (Y++P.flatMap Pulse.use)=
      weight (radial T s) (taskVertices (ascent T s) (T.dep s) Q) := weight_perm p _
  have main : weight (radial T s) (mainRange (ascent T s) 0 (T.dep s))=0 := by
    rw [constant_weight (m:=0),Nat.mul_zero]
    intro x hx
    obtain ⟨i,_,hi,rfl⟩ := mainRange_mem.mp hx
    exact (center_level vs (i:=i) (by omega)).2
  have side : weight (radial T s) (Q.map Prod.snd)=Q.length := by
    rw [constant_weight (m:=1),Nat.mul_one,List.length_map]
    intro x hx
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp hx
    have park := (h.good.1 q m).2
    have lv : level T s q.2=q.1 := parking_projection (ascent_spine vs) park
    unfold radial
    rw [lv]
    exact park.edge.2.2
  rw [← weight_append,e,taskVertices,weight_append,main,side,Nat.zero_add]
#print axioms Schedule.demand

theorem tip_price (link : es.map receiptKey=P.map pulseKey)
    (localTip : ∀ q∈P, weight (radial T s) q.emit=(if q.emit.length=2 then 1 else 0)) :
    weight (radial T s) (P.flatMap Pulse.emit)=tips es := by
  induction es generalizing P with
  | nil =>
    have p : P=[] := by simpa using link.symm
    rw [p]; rfl
  | cons e es ih =>
    cases P with
    | nil => simp at link
    | cons q P =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at link
      have eq : e.pick.y=q.emit.length := congrArg (fun a => a.2.2.2) link.1
      rw [List.flatMap_cons,weight_append,localTip _ (.head _),
        ih link.2 (fun r h => localTip r (.tail _ h))]
      simp only [tips,List.map_cons,List.sum_cons,eq]
#print axioms tip_price

-- Only concrete local witnesses are required. All horizontal fees and end counts
-- follow from the scan, and the matching itself is constructed by Schedule.build.
theorem Replay.restore_local (g : Replay T s A t (rows T s A) es n)
    (vs : T.valid s) (ns : s≠T.root) (off : ArithmeticOffer T s A t d)
    (h : Schedule T s Q P Y) (link : es.map receiptKey=P.map pulseKey)
    (task : ∀ e∈es, atLevel (level T s) Y e.layer.idx + e.pick.x=1+e.pick.stop)
    (localTip : ∀ q∈P, weight (radial T s) q.emit=(if q.emit.length=2 then 1 else 0))
    {D : PairList Nat} {X Z : List Nat}
    (supply : (es.flatMap Receipt.supply).Perm (src D++X))
    (targets : (dst D++Z).Perm (List.replicate t.b.natAbs (T.par s)++Y))
    (amount : D.length=saved es)
    (agree : ∀ e∈D, level T s e.1=level T s e.2)
    (direct : ∀ e∈D, T.cutTree.distance e.1 e.2+2=radial T s e.1+radial T s e.2) :
    ∃ f, SharedFront T s A t f ∧ f≤n :=
  g.restore vs ns off h link task ((g.park_count link).trans h.toCalendar.park_count)
    (h.demand vs) (tip_price link localTip) supply targets amount agree direct
#print axioms Replay.restore_local

end Scan
end P2775Temporal
