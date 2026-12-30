import ParcelCalendar
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}
variable {es : List Receipt} {e : Receipt} {P : List Pulse} {q : Pulse} {Y : List Nat}

theorem Replay.assemble (g : Replay T s A t (rows T s A) es n)
    (vs : T.valid s) (va : ValidHoles T.cutTree A) :
    ∃ Q P Y D X Z, Schedule T s Q P Y ∧ es.map receiptKey=P.map pulseKey ∧
      (∀ e∈es, atLevel (level T s) Y e.layer.idx+e.pick.x=1+e.pick.stop) ∧
      (∀ q∈P, weight (radial T s) q.emit=(if q.emit.length=2 then 1 else 0)) ∧
      (es.flatMap Receipt.supply).Perm (src D++X) ∧
      (dst D++Z).Perm (List.replicate t.b.natAbs (T.par s)++Y) ∧
      D.length=saved es ∧ (∀ a∈D, level T s a.1=level T s a.2) ∧
      ∀ a∈D, T.cutTree.distance a.1 a.2+2=radial T s a.1+radial T s a.2 := by
  classical
  have ex (e : Receipt) : ∃ B, e∈es → Filled T s e B := by
    by_cases m : e∈es
    · obtain ⟨b,h⟩ := g.local_tasks vs va m
      exact ⟨_,fun _ => h⟩
    · exact ⟨⟨[],⟨0,0,[],[]⟩,[],[]⟩,fun a => False.elim (m a)⟩
  let B := fun e => (ex e).choose
  have h (e) (m : e∈es) : Filled T s e (B e) := (ex e).choose_spec m
  have sch := g.parcel_schedule vs h
  let D := es.flatMap fun e => (B e).pairs
  let Y := es.flatMap fun e => (B e).initial
  have ds : (src D).Sublist (es.flatMap Receipt.supply) := by
    rw [src,show D=es.flatMap fun e => (B e).pairs from rfl,List.map_flatMap]
    exact join_sub fun e m => (h e m).supply
  have dy : (dst D).Sublist Y := by
    rw [dst,show D=es.flatMap fun e => (B e).pairs from rfl,List.map_flatMap]
    exact join_sub fun e m => (h e m).target
  have nd := g.distinct (by rw [row_indices]; exact List.nodup_range')
  have ns := (nodup_append_iff.mp nd).1
  have ny := (nodup_append_iff.mp sch.cover.1).1
  have ps := split_subset (ds.nodup ns) ns ds.subset
  have py := split_subset (dy.nodup ny) ny dy.subset
  have pt := (py.append_left (List.replicate t.b.natAbs (T.par s))).trans
    (List.perm_append_comm_assoc _ _ _)
  refine ⟨_,_,Y,D,_,_,sch,?_,?_,?_,ps,pt.symm,?_,?_,?_⟩
  · rw [List.map_map]
    exact List.map_inj_left.mpr fun e m => (h e m).key
  · intro e me
    have loc (b) (mb : b∈es) (x) (mx : x∈(B b).initial) : level T s x=b.layer.idx := by
      apply (h b mb).levelAt
      rw [← (h b mb).split]
      exact List.mem_append_right _ mx
    have c := one_row (L:=es) (key:=fun e => e.layer.idx) (part:=fun e => (B e).initial)
      (by rw [g.indices]; exact List.nodup_range') loc me
    exact (congrArg (· + e.pick.x) c).trans (h e me).size
  · intro q mq
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp mq
    exact (h e m).tip
  · unfold D saved
    rw [List.length_flatMap]
    exact congrArg List.sum (List.map_inj_left.mpr fun e m => (h e m).count)
  · intro a ma
    obtain ⟨e,m,m'⟩ := List.mem_flatMap.mp ma
    exact (h e m).same _ m'
  · intro a ma
    obtain ⟨e,m,m'⟩ := List.mem_flatMap.mp ma
    exact (h e m).direct _ m'
#print axioms Replay.assemble

theorem Run.restore (g : Run t (rows T s A) n) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (off : ArithmeticOffer T s A t d) :
    ∃ f, SharedFront T s A t f ∧ f≤n := by
  obtain ⟨es,r⟩ := replay_exists vs va g (fun _ h => h)
  obtain ⟨Q,P,Y,D,X,Z,h,link,task,tip,supply,targets,amount,agree,direct⟩ := r.assemble vs va
  exact r.restore_local vs ns off h link task tip supply targets amount agree direct
#print axioms Run.restore

def ScanBudget (T : RootedTree) (W : World) (n : Nat) :=
  ∃ t p f, ArithmeticOffer T W.robot W.holes t p ∧ Run t (rows T W.robot W.holes) f ∧
    p+f+T.dep W.robot≤n

variable {W : World}

theorem ScanBudget.real (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (g : ScanBudget T W n) :
    RealBudget T W n := by
  obtain ⟨t,p,f,off,r,h⟩ := g
  obtain ⟨b,front,le⟩ := r.restore vs ns va off
  exact ArithmeticBudget.select vs ns va ⟨t,p,b,off,front,by omega⟩
#print axioms ScanBudget.real

theorem ScanBudget.solves (vs : T.valid W.robot) (va : ValidHoles T.cutTree W.holes)
    (ha : W.holes W.robot=true) (g : ScanBudget T W n) : SolvesWithin T W n := by
  apply (real_budget_iff vs va ha n).mpr
  by_cases h : W.robot=T.root
  · exact .inl h
  · exact .inr ⟨h,g.real vs h va⟩
#print axioms ScanBudget.solves

end Scan
end P2775Temporal
