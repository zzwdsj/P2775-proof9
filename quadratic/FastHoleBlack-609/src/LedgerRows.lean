import LedgerPrice
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

variable {X Y : List Nat} {es : List Receipt} {P : List Pulse} {f : Nat → Nat}

theorem one_row {α : Type} {key : α → Nat} {part : α → List Nat} {L : List α}
    (nd : (L.map key).Nodup) (loc : ∀ e∈L, ∀ x∈part e, f x=key e) {e : α} (m : e∈L) :
    atLevel f (L.flatMap part) (key e)=(part e).length := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    have rest : ∀ b∈L, ∀ x∈part b, f x=key b := fun b h => loc _ (.tail _ h)
    unfold atLevel
    rw [List.flatMap_cons,List.countP_append]
    rcases List.mem_cons.mp m with rfl|h
    · rw [List.countP_eq_length.mpr (fun x hx => decide_eq_true (loc _ (.head _) x hx))]
      rw [List.countP_eq_zero.mpr _,Nat.add_zero]
      intro x hx eq
      obtain ⟨b,mb,xm⟩ := List.mem_flatMap.mp hx
      exact no (List.mem_map.mpr ⟨b,mb,(rest b mb x xm).symm.trans (of_decide_eq_true eq)⟩)
    · rw [List.countP_eq_zero.mpr _,Nat.zero_add]
      · exact ih tail rest h
      · intro x hx eq
        exact no (List.mem_map.mpr ⟨_,h,(of_decide_eq_true eq).symm.trans (loc _ (.head _) x hx)⟩)
#print axioms one_row

theorem Replay.supply_layer (g : Replay T s A t rs es n) :
    ∀ e∈es, ∀ x∈e.supply, level T s x=e.layer.idx := by
  induction g with
  | nil => simp
  | cons _ dr _ ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl|m
    · exact fun x hx => dr.whereAt x (List.mem_append_left _ hx)
    · exact ih e m
#print axioms Replay.supply_layer

theorem Replay.supply_count (g : Replay T s A t (rows T s A) es n) {e : Receipt} (m : e∈es) :
    atLevel (level T s) (es.flatMap Receipt.supply) e.layer.idx=e.supply.length := by
  have idx := congrArg (List.map Layer.idx) g.layers
  rw [row_indices,List.map_map] at idx
  exact one_row (key:=Layer.idx ∘ Receipt.layer) (part:=Receipt.supply)
    (by rw [idx]; exact List.nodup_range') g.supply_layer m
#print axioms Replay.supply_count

theorem Ordered.pulse (o : Ordered f P) {q : Pulse} (m : q∈P) :
    atLevel f (P.flatMap Pulse.emit) q.idx=q.emit.length ∧
    atLevel f (P.flatMap Pulse.use) q.idx=q.use.length := by
  have nd : (P.map Pulse.idx).Nodup :=
    List.pairwise_map.mpr (o.1.imp fun h => Nat.ne_of_lt h)
  exact ⟨one_row nd (part:=Pulse.emit) (fun r h x b => o.2 r h x (List.mem_append_right _ b)) m,
    one_row nd (part:=Pulse.use) (fun r h x b => o.2 r h x (List.mem_append_left _ b)) m⟩
#print axioms Ordered.pulse

def pulseKey (q : Pulse) := (q.idx,q.stop,q.use.length,q.emit.length)
def receiptKey (e : Receipt) := (e.layer.idx,e.pick.stop,e.pick.x,e.pick.y)

theorem Replay.counts (g : Replay T s A t rs es n)
    (link : es.map receiptKey=P.map pulseKey) : Counts t.a t.l P := by
  induction g generalizing P with
  | nil d =>
    have p : P=[] := by simpa using link.symm
    rw [p,d.1,d.2.1]
    exact .nil
  | @cons t e rs es n leg _ _ ih =>
    cases P with
    | nil => simp at link
    | cons q P =>
      simp only [List.map_cons,List.cons.injEq,receiptKey,pulseKey,Prod.mk.injEq] at link
      obtain ⟨⟨_,st,x,y⟩,rem⟩ := link
      have rest := ih rem
      refine .cons (by rw [← x]; exact leg.available) ?_
      simpa only [out,st,x,y] using rest
#print axioms Replay.counts

theorem Replay.scheduled (g : Replay T s A t (rows T s A) es n)
    (vs : T.valid s) (ns : s≠T.root) (neg : t.b≤0) (h : Schedule T s Q P Y)
    (link : es.map receiptKey=P.map pulseKey)
    (task : ∀ e∈es, atLevel (level T s) Y e.layer.idx + e.pick.x=1+e.pick.stop) :
    let X := es.flatMap Receipt.supply
    let U := P.flatMap Pulse.emit
    let V := P.flatMap Pulse.use
    Counts t.a t.l P ∧ X.length=t.b.natAbs+Y.length ∧ t.a+t.l+U.length=V.length ∧
      n=fees es + lineBill (level T s) X (List.replicate t.b.natAbs (T.par s)++Y) (T.dep s) +
        lineBill (level T s) (List.replicate (t.a+t.l) (T.par s)++U) V (T.dep s) := by
  have pos : ∀ x, Tasks T s Q x → 0<level T s x :=
    fun _ m => task_vertex_positive (ascent_spine vs) h.good m
  refine ⟨g.counts link,g.priced vs ns neg
    (fun _ m => g.positive (List.mem_append_left _ m))
    (fun x m => pos _ ((h.cover.2 x).mp (List.mem_append_left _ m)))
    (fun x m => pos _ (h.real x m))
    (fun x m => pos _ ((h.cover.2 x).mp (List.mem_append_right _ m))) ?_⟩
  intro e m
  have mem : receiptKey e∈P.map pulseKey := by rw [← link]; exact List.mem_map.mpr ⟨e,m,rfl⟩
  obtain ⟨q,mq,eq⟩ := List.mem_map.mp mem
  simp only [pulseKey,receiptKey,Prod.mk.injEq] at eq
  obtain ⟨idx,_,x,y⟩ := eq
  obtain ⟨em,use⟩ := h.ordered.pulse mq
  rw [idx,y] at em
  rw [idx,x] at use
  exact ⟨g.supply_count m,task e m,em,use⟩
#print axioms Replay.scheduled

theorem zero_anchor (vs : T.valid s) (ns : s≠T.root) (m : Nat) (X : List Nat) :
    weight (radial T s) (List.replicate m (T.par s)++X)=weight (radial T s) X := by
  have z : radial T s (T.par s)=0 :=
    (center_level vs (i:=1) (by have := T.depth_step _ vs ns; omega)).2
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append]
    simp only [weight,List.map_cons,List.sum_cons,z,Nat.zero_add] at ih ⊢
    exact ih
#print axioms zero_anchor

end Scan
end P2775Temporal
