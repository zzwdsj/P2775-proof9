import ReleaseBuild
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

variable {P : List Pulse} {q : Pulse} {u k U K : List Nat} {R D : PairList Nat} {f : Nat → Nat}
variable {l : Nat}
variable {M : PairList Nat} {Y : List Nat} {c : Nat}

def Sync (P : List Pulse) (Q : List ParkEntry) :=
  ∀ i, i∈layers Q ↔ ∃ q∈P, q.stop=1 ∧ q.idx=i

structure Calendar (T : RootedTree) (s : Nat) (Q : List ParkEntry) (P : List Pulse) : Prop where
  good : Good T s Q
  sync : Sync P Q
  ordered : Ordered (level T s) P
  pos : ∀ q∈P, 0<q.idx

structure Schedule (T : RootedTree) (s : Nat) (Q : List ParkEntry) (P : List Pulse)
    (Y : List Nat) : Prop extends Calendar T s Q P where
  unique : (P.flatMap Pulse.emit).Nodup
  real : ∀ x∈P.flatMap Pulse.emit, Tasks T s Q x
  cover : Covers (Tasks T s Q) (Y++P.flatMap Pulse.use)

theorem Sync.gate (h : Sync P Q) :
    Gate P i j ↔ ∃ r∈layers Q, i<r ∧ r<j := by
  constructor
  · rintro ⟨q,m,b,lo,hi⟩
    exact ⟨_,(h q.idx).mpr ⟨_,m,b,rfl⟩,lo,hi⟩
  · rintro ⟨r,m,lo,hi⟩
    obtain ⟨q,n,b,rfl⟩ := (h _).mp m
    exact ⟨_,n,b,lo,hi⟩
#print axioms Sync.gate

theorem swap_tasks (Y u k : List Nat) (R : PairList Nat) :
    ((u++k)++(Y++dst R)).Perm (Y++(u++(k++dst R))) := by
  rw [← List.append_assoc u k (dst R)]
  exact List.perm_append_comm_assoc _ _ _
#print axioms swap_tasks

theorem Matrix.schedule (g : Matrix T s Q E u k c M R Y) (cal : Calendar T s Q P)
    (rel : (src R).Perm (P.flatMap Pulse.emit))
    (uses : (u++(k++dst R)).Perm (P.flatMap Pulse.use)) :
    Schedule T s Q P Y ∧ Counts u.length k.length P := by
  have pm := (swap_tasks Y u k R).trans (uses.append_left Y)
  have flow : Flow (level T s) P u k R :=
    ⟨rel,uses,fun x m => cal.sync.gate.mpr (g.waitFor x m),
      fun e h => cal.sync.gate.mpr (g.release e h).2.2⟩
  refine ⟨⟨cal,rel.nodup_iff.mp g.relND,?_,pm.nodup_iff.mp g.cover.1,
    fun x => pm.mem_iff.symm.trans (g.cover.2 x)⟩,flow.counts cal.ordered⟩
  intro x hx
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp (rel.mem_iff.mpr hx)
  exact (g.release e m).1
#print axioms Matrix.schedule

def releaseBill (T : RootedTree) (s : Nat) (P : List Pulse) (a l : Nat) :=
  estimate T s (List.replicate (a+l) (T.par s)++P.flatMap Pulse.emit) (P.flatMap Pulse.use)

theorem release_eq (T : RootedTree) (s : Nat)
    (rel : (src R).Perm (P.flatMap Pulse.emit))
    (uses : (u++(k++dst R)).Perm (P.flatMap Pulse.use)) :
    let B := entered (T.par s) u k R
    estimate T s (src B) (dst B)=releaseBill T s P u.length k.length := by
  have e (xs : List Nat) : (xs.map (fun z => (T.par s,z))).map Prod.fst =
      List.replicate xs.length (T.par s) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.length_cons,List.replicate_succ]; exact congrArg (_ :: ·) ih
  apply estimate_perm
  · rw [src,entered,List.map_append,e,List.length_append]
    exact rel.append_left _
  · have ident (xs : List Nat) : xs.map (fun x => x)=xs := by simp
    simpa only [dst,entered,List.map_append,List.map_map,Function.comp_def,ident,
      List.append_assoc] using uses
#print axioms release_eq

theorem Matrix.scheduled_lower (g : Matrix T s Q E u k c M R Y)
    (vs : T.valid s) (ns : s≠T.root) (cal : Calendar T s Q P)
    (rel : (src R).Perm (P.flatMap Pulse.emit))
    (uses : (u++(k++dst R)).Perm (P.flatMap Pulse.use)) :
    estimate T s (src M) (List.replicate c (T.par s)++Y)+releaseBill T s P u.length k.length ≤
      matrixPrice T s u k M R+cost (rebate T s) M := by
  have low := g.lower vs ns cal.good
  dsimp only at low
  rw [release_eq T s rel uses,estimate_perm T s (.refl _) g.targets] at low
  exact low
#print axioms Matrix.scheduled_lower

theorem Schedule.build (h : Schedule T s Q P Y) (vs : T.valid s) (ns : s≠T.root)
    (cnt : Counts a l P) {X Z : List Nat}
    (initND : (src D++X).Nodup) (stock : ∀ x∈src D++X, E x=true ∧ 0<level T s x)
    (targets : (dst D++Z).Perm (List.replicate c (T.par s)++Y))
    (len : X.length=Z.length) (agree : ∀ e∈D, level T s e.1=level T s e.2)
    (direct : ∀ e∈D, T.cutTree.distance e.1 e.2+2=radial T s e.1+radial T s e.2) :
    ∃ F u k b, FrontPlan T s Q E F u k b ∧
      u.length=a ∧ k.length=l ∧ b.length=c ∧
      (∀ x, x∈src D++X ↔ (false,x)∈b++F.map Prod.fst) ∧
      frontPrice T s F u k b+2*D.length ≤
        estimate T s (src D++X) (List.replicate c (T.par s)++Y)+releaseBill T s P a l := by
  obtain ⟨u,k,R,rfl,rfl,g⟩ := cnt.realize h.ordered h.pos
  have t := (swap_tasks Y u k R).trans (g.tasks.append_left Y)
  have sv (e : Nat×Nat) (m : e∈R) : Tasks T s Q e.1 :=
    h.real e.1 (g.sources.mem_iff.mp (List.mem_map.mpr ⟨_,m,rfl⟩))
  obtain ⟨F,b,p,hb,q,bill⟩ := build_initial vs ns h.good initND stock targets
    (g.sources.nodup_iff.mpr h.unique)
    (fun e m => ⟨sv e m,task_vertex_positive (ascent_spine vs) h.good (sv e m),
      h.sync.gate.mp (g.strict e m)⟩)
    (u:=u) (k:=k) ⟨t.nodup_iff.mpr h.cover.1,fun x => t.mem_iff.trans (h.cover.2 x)⟩
    (fun x m => h.sync.gate.mp (g.wait x m)) len agree direct
  rw [release_eq T s g.sources g.tasks,estimate_perm T s (.refl _) targets] at bill
  exact ⟨_,_,_,_,p,rfl,rfl,hb,q,bill⟩
#print axioms Schedule.build

end Scan
end P2775Temporal
