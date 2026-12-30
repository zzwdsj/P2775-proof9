import TaggedRoute
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}

theorem Routing.rewire (g : Routing T y P A L)
    (ns : (M.map Prod.fst).Nodup) (dst : (M.map Prod.snd).Perm (L.map Prod.snd))
    (ok : ∀ e∈M, CanSend T y P A e.1 e.2) : Routing T y P A M :=
  ⟨ns,dst.nodup_iff.mpr g.unique,fun z => dst.mem_iff.trans (g.cover z),ok⟩

theorem Routing.pick (g : Routing T y P A L) (tx : Tasks T y P x) : ∃ a, (a,x)∈L := by
  obtain ⟨⟨a,z⟩,mem,eq⟩ := List.mem_map.mp ((g.cover x).mpr tx)
  exact ⟨a,eq ▸ mem⟩

def Own (x : Nat) : Wire := ((false,x),x)

theorem Routing.self_swap (g : Routing T y P A L) (free : A x=true) (pos : 0<level T y x)
    (inc : (b,x)∈L)
    (redirect : ∀ v, ((false,x),v)∈L → CanSend T y P A b v) :
    ∃ M, Routing T y P A M ∧ travel T M ≤ travel T L ∧ Own x∈M ∧
      ∀ e∈L, e.1≠(false,x) → e.2≠x → e∈M := by
  obtain ⟨R,hp⟩ := pull_front inc
  have a := g.perm hp
  have own : CanSend T y P A (false,x) x := ⟨free,pos⟩
  have zero : T.cutTree.distance x x=0 := dist_diag _ _
  have left : ∀ e∈L, e.2≠x → e∈R := by
    intro e he ne
    exact (List.mem_cons.mp (hp.mem_iff.mp he)).resolve_left (fun eq => ne (by rw [eq]))
  rw [travel_perm T hp]
  by_cases used : (false,x)∈R.map Prod.fst
  · obtain ⟨⟨c,v⟩,hm,eq⟩ := List.mem_map.mp used
    change c=(false,x) at eq
    subst c
    obtain ⟨S,hs⟩ := pull_front hm
    have ar := a.perm (.cons _ hs)
    have n : (b::(false,x)::S.map Prod.fst).Nodup := ar.sources
    have nv : ((false,x)::b::S.map Prod.fst).Nodup :=
      (List.Perm.swap _ _ _).nodup_iff.mp n
    refine ⟨Own x::(b,v)::S,ar.rewire nv (.refl _) ?_,?_,.head _,?_⟩
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl|rfl|he
      · exact own
      · exact redirect v (hp.mem_iff.mpr (.tail _ hm))
      · exact ar.send e (.tail _ (.tail _ he))
    · rw [travel_perm T (.cons (b,x) hs)]
      change T.cutTree.distance x x + (T.cutTree.distance b.2 v + travel T S) ≤
        T.cutTree.distance b.2 x + (T.cutTree.distance x v + travel T S)
      have tri : T.cutTree.distance b.2 v ≤ T.cutTree.distance b.2 x + T.cutTree.distance x v :=
        dist_triangle _ _ _ _
      omega
    · intro e he ne nx
      exact .tail _ (.tail _ ((List.mem_cons.mp (hs.mem_iff.mp (left e he nx))).resolve_left
        (fun eq => ne (by rw [eq]))))
  · have nr : (R.map Prod.fst).Nodup := (List.nodup_cons.mp a.sources).2
    refine ⟨Own x::R,a.rewire (List.nodup_cons.mpr ⟨used,nr⟩) (.refl _) ?_,?_,.head _,?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact own
      · exact a.send e (.tail _ he)
    · change T.cutTree.distance x x + travel T R ≤ T.cutTree.distance b.2 x + travel T R
      omega
    · exact fun e he _ nx => .tail _ (left e he nx)

theorem Routing.initial_self (g : Routing T y P A L) (free : A x=true) (pos : 0<level T y x)
    (inc : ((false,v),x)∈L) :
    ∃ M, Routing T y P A M ∧ travel T M ≤ travel T L ∧ Own x∈M ∧
      ∀ e∈L, e.1≠(false,x) → e.2≠x → e∈M :=
  g.self_swap free pos inc (fun _ _ => g.send _ inc)

-- CHECKPOINT Routing.initial_self 与 self_swap 交换中心初始源，含未用时撤销及保留无关弧。
#print axioms Routing.self_swap
#print axioms Routing.initial_self
end P2775Temporal
