import PaySlots
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

open Pay
variable {r z : Slot} {o t : Bins}

def Slot.debit (r : Slot) : List Supply :=
  ((r.one G ++ r.one S).map (Prod.mk false)) ++ (r.one Y).map (Prod.mk true)

def Bins.debits (t : Bins) : List Supply :=
  ((t.G ++ t.S).map (Prod.mk false)) ++ t.Y.map (Prod.mk true)

theorem debit_perm (r z : Slot) :
    (r.debit ++ z.debit).Perm (spent r z).debits := by
  apply List.perm_iff_count.mpr
  intro b
  simp only [Slot.debit,Bins.debits,spent,List.map_append,List.count_append]
  omega

theorem home_nd (ax : Axis T y s h) : (home T y h).Nodup :=
  (List.nodup_cons.mp (mainWalk_nodup (ascent_spine ax.vy) 0 h (by have := ax.bound; omega))).2

theorem supply_swap (ax : Axis T y s h) (two : 2≤h) (x : Nat) :
    ((core T y h (some x)).map Prod.fst ++ [(false,ascent T y 2)]).Perm
      ((home T y h).map (Prod.mk false) ++ [(true,x)]) := by
  obtain ⟨l,p⟩ := pull_front (show ascent T y 2∈home T y h from
    mainRange_mem.mpr ⟨2,by decide,by omega,rfl⟩)
  have no := (List.nodup_cons.mp (p.nodup_iff.mp (home_nd ax))).1
  have e : ((l.map (supplyHome T y (some x))).map Prod.fst)=l.map (Prod.mk false) := by
    rw [List.map_map]
    exact List.map_congr_left fun z mz => by
      have ne : z≠ascent T y 2 := fun eq => no (eq ▸ mz)
      simp [supplyHome,ne,Own]
  refine (((p.map (supplyHome T y (some x))).map Prod.fst).append_right _).trans
    (List.Perm.trans ?_ ((p.map (Prod.mk false)).append_right _).symm)
  rw [List.map_cons,List.map_cons,List.map_cons,e]
  apply List.perm_iff_count.mpr
  intro b
  simp only [supplyHome,if_true,List.cons_append,List.count_cons,List.count_append]
  omega

theorem Slots.sources (a : Slots T y h o r z) (ax : Axis T y s h) :
    ((core T y h r.relay ++ wires T y r z).map Prod.fst).Perm
      ((home T y h).map (Prod.mk false) ++ (spent r z).debits) := by
  have right : (z.wires T y false).map Prod.fst=z.debit := by
    cases z with | mk k x v => cases k <;> rfl
  have left : ((core T y h r.relay).map Prod.fst ++ (r.wires T y true).map Prod.fst).Perm
      ((home T y h).map (Prod.mk false) ++ r.debit) := by
    have base : (core T y h none).map Prod.fst=(home T y h).map (Prod.mk false) := by
      rw [core,List.map_map]; rfl
    cases r with
    | mk k x v =>
      cases k
      all_goals first
        | exact supply_swap ax (a.legal.relay rfl) x
        | simp [Slot.relay,Slot.wires,Slot.debit,Slot.one,base]
  rw [wires,List.map_append,List.map_append,right,← List.append_assoc]
  apply (left.append_right _).trans
  rw [List.append_assoc]
  exact (debit_perm r z).append_left _

theorem side_not_home (ax : Axis T y s h) (side : SideAt T y i x) : x∉home T y h := by
  intro m
  obtain ⟨j,_,hi,rfl⟩ := mainRange_mem.mp m
  have eq : level T y (ascent T y j)=j := spine_project (ascent_spine ax.vy) (by have := ax.bound; omega)
  exact side.off (by rw [← side.level_eq ax.vy,eq])

theorem debits_unique {b : Bins} :
    b.debits.Nodup ↔ (b.G++b.S).Nodup ∧ b.Y.Nodup := by
  simp [Bins.debits,List.Nodup,List.pairwise_append,List.pairwise_map,and_assoc,and_left_comm,and_comm]

theorem Slots.sub (a : Slots T y h o r z) :
    (spent r z).G ⊆ o.G ∧ (spent r z).S ⊆ o.S ∧ (spent r z).Y ⊆ o.Y := by
  have sub (r : Slot) (k : Pay) (l : List Nat) (m : r.kind=k → r.src∈l) : r.one k ⊆ l := by
    unfold Slot.one
    split
    · simpa using m (by assumption)
    · simp
  exact ⟨List.append_subset.mpr ⟨sub _ _ _ a.srcU.1,sub _ _ _ a.srcS.1⟩,
    List.append_subset.mpr ⟨sub _ _ _ a.srcU.2.1,sub _ _ _ a.srcS.2.1⟩,
    List.append_subset.mpr ⟨sub _ _ _ a.srcU.2.2,sub _ _ _ a.srcS.2.2⟩⟩

theorem Slots.distinct (a : Slots T y h o r z) (ax : Axis T y s h) (inv : Inventory T y s h A o) :
    ((core T y h r.relay ++ wires T y r z).map Prod.fst).Nodup ↔
    (spent r z).G.Nodup ∧ (spent r z).S.Nodup ∧ (spent r z).Y.Nodup := by
  rw [(a.sources ax).nodup_iff,nodup_append_iff,debits_unique,nodup_append_iff]
  constructor
  · exact fun b => ⟨b.2.1.1.1,b.2.1.1.2.1,b.2.1.2⟩
  rintro ⟨ng,ns,ny⟩
  obtain ⟨sg,ss,_⟩ := a.sub
  refine ⟨List.pairwise_map.mpr ((home_nd ax).imp fun ne e => ne (congrArg Prod.snd e)),
    ⟨⟨ng,ns,fun x mx v mv => (nodup_append_iff.mp (inv.sep ax.vy)).2.2 _ (sg mx) _ (ss mv)⟩,ny⟩,?_⟩
  rintro _ m b mb rfl
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  simp [Bins.debits] at mb
  rcases mb with mg|ms
  · exact side_not_home ax ((inv.peer.mem _).mp (sg mg)).2 mx
  · exact side_not_home ax ((inv.other.mem _).mp (ss ms)).2.2 mx

#print axioms debit_perm
#print axioms home_nd
#print axioms supply_swap
#print axioms Slots.sources
#print axioms side_not_home
#print axioms debits_unique
#print axioms Slots.sub
#print axioms Slots.distinct

end P2775Temporal
