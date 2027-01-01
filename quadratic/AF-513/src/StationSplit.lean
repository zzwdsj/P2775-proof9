import StationCore
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

variable {q : Option Nat} {c : List Nat} {a' l' : List Supply}

theorem pull_wires (sub : M ⊆ L) (n : (M.map Prod.snd).Nodup) :
    ∃ W, L.Perm (M++W) := by
  induction M generalizing L with
  | nil => exact ⟨L,.refl _⟩
  | cons e M ih =>
    obtain ⟨R,p⟩ := pull_front (sub (.head _))
    obtain ⟨no,nd⟩ := List.nodup_cons.mp n
    obtain ⟨W,w⟩ := ih (L:=R) (by
      intro x mx
      rcases List.mem_cons.mp (p.mem_iff.mp (sub (.tail _ mx))) with rfl|m
      · exact False.elim (no (List.mem_map.mpr ⟨_,mx,rfl⟩))
      · exact m) nd
    exact ⟨W,p.trans (.cons _ w)⟩

theorem RearPlan.permute (g : RearPlan T y h P A L a' l' c) (p : L.Perm M) :
    RearPlan T y h P A M a' l' c := by
  have perm := (p.map Prod.snd).append_right c
  exact ⟨((p.map Prod.fst).append_right _).nodup_iff.mp g.distinct,
    ⟨perm.nodup_iff.mp g.tasks.1,fun v => perm.mem_iff.symm.trans (g.tasks.2 v)⟩,
    fun e he => g.pair _ (p.mem_iff.mpr he),g.ready,g.locked⟩

theorem pick_perm (T : RootedTree) (y s h : Nat) (P : List ParkEntry) (A : Holes)
    (p : L.Perm M) (flag : Bool) (n : Nat) :
    pickStock T y s h P A L flag n=pickStock T y s h P A M flag n := by
  have eq : StockTest T y h P A L flag=StockTest T y h P A M flag := by
    funext b
    simp only [StockTest,(p.map Prod.fst).mem_iff]
  classical
  unfold pickStock rowStock
  simp only [eq]

theorem Centered.split_core (ax : Axis T y s h) (pk : Good T y P) (cent : Centered T y h P L) :
    ∃ q W, L.Perm (core T y h q++W) ∧ Supported T y h P W q := by
  obtain ⟨q,sub,sup⟩ := cent.core_sub
  have nd : ((core T y h q).map Prod.snd).Nodup := by
    rw [core_targets]
    exact (List.nodup_cons.mp (mainWalk_nodup (ascent_spine ax.vy) 0 h (by have := ax.bound; omega))).2
  obtain ⟨W,p⟩ := pull_wires sub nd
  refine ⟨q,W,p,?_⟩
  intro x eq
  obtain ⟨two,z,mp,mw⟩ := sup _ eq
  refine ⟨two,z,mp,(List.mem_append.mp (p.mem_iff.mp mw)).resolve_left ?_⟩
  intro m
  have bad : z∈(core T y h q).map Prod.snd := List.mem_map.mpr ⟨_,m,rfl⟩
  rw [core_targets] at bad
  obtain ⟨i,_,hi,e⟩ := mainRange_mem.mp bad
  exact park_off_spine (ascent_spine ax.vy) (pk.1 _ mp).2 (by have := ax.bound; omega) e

theorem pick_spec (ax : Axis T y s h) (pk : Good T y P) (va : ValidHoles T.cutTree A)
    (R : List Wire) (flag : Bool) (a : Nat) :
    let xs := pickStock T y s h P A R flag a
    xs.Nodup ∧ (∀ b∈xs, StockTest T y h P A R flag b) := by
  obtain ⟨nd,mem⟩ := row_ok ax pk va R flag
  have p := rank_perm T s (rowStock T y h P A R flag)
  exact ⟨(List.take_sublist _ _).nodup (p.nodup_iff.mpr nd),
    fun b m => (mem b).mp (p.subset (List.take_subset _ _ m))⟩

theorem build_picks (ax : Axis T y s h) (pk : Good T y P) (va : ValidHoles T.cutTree A)
    (nd : (L.map Prod.fst).Nodup) (tasks : Covers (Before T y h P) (L.map Prod.snd ++ c))
    (ok : ∀ e∈L, level T y e.1.2≤h ∧ CanSend T y P A e.1 e.2) (a l : Nat) :
    RearPlan T y h P A L (pickStock T y s h P A L true a) (pickStock T y s h P A L false l) c := by
  obtain ⟨nu,mu⟩ := pick_spec ax pk va L true a
  obtain ⟨nt,mt⟩ := pick_spec ax pk va L false l
  refine ⟨?_,tasks,ok,fun b m => ⟨(mu _ m).2.1,(mu _ m).2.2.mpr rfl⟩,
    fun b m => ⟨(mt _ m).2.1,fun u => Bool.noConfusion ((mt _ m).2.2.mp u)⟩⟩
  refine nodup_append_iff.mpr ⟨nd,nodup_append_iff.mpr ⟨nu,nt,?_⟩,?_⟩
  · rintro b mb z mz rfl
    exact Bool.noConfusion ((mt _ mz).2.2.mp ((mu _ mb).2.2.mpr rfl))
  · rintro b mb z mz rfl
    rcases List.mem_append.mp mz with m|m
    · exact (mu _ m).1 mb
    · exact (mt _ m).1 mb

#print axioms pull_wires
#print axioms RearPlan.permute
#print axioms pick_perm
#print axioms Centered.split_core
#print axioms build_picks

end P2775Temporal
