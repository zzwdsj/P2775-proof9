import SortedInterface
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

variable {C : Region} {f : Bool} {xs ds : List Nat}

def origins (L : List Wire) := (L.map Prod.fst).map Prod.snd

def InBatch (C : Region) (f : Bool) (b : Supply) := b.1=f ∧ C b.2=true

structure WireBatch (C : Region) (f : Bool) (L R : List Wire) : Prop where
  inside : ∀ e∈L, InBatch C f e.1
  outside : ∀ e∈R, ¬InBatch C f e.1

theorem Routing.batch (g : Routing T y P A M) (C : Region) (f : Bool) :
    ∃ L R, Routing T y P A (L++R) ∧ WireBatch C f L R ∧ travel T M=travel T L+travel T R := by
  obtain ⟨L,R,hp,hl,hr⟩ := divide_list M (fun e => InBatch C f e.1)
  exact ⟨L,R,g.perm hp,⟨hl,hr⟩,(travel_perm T hp).trans (travel_append T L R)⟩

theorem WireBatch.used (part : WireBatch C f L R) (g : Routing T y P A (L++R))
    (va : ValidHoles T.cutTree A)
    (init : ∀ e∈L, CanSend T y P A e.1 e.2 → A e.1.2=true) :
    (origins L).Nodup ∧ origins L ⊆ points T A C := by
  have nd := g.sources
  rw [List.map_append] at nd
  constructor
  · have eq : L.map Prod.fst=(origins L).map (Prod.mk f) := by
      simp only [origins,List.map_map,Function.comp_def]
      exact List.map_congr_left fun e he => Prod.ext (part.inside _ he).1 rfl
    have a := (nodup_append_iff.mp nd).1
    rw [eq,List.Nodup,List.pairwise_map] at a
    exact a.imp (fun ne h => ne (by rw [h]))
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    have free := init _ he (g.send _ (List.mem_append_left _ he))
    exact List.mem_filter.mpr ⟨va _ free,(Bool.and_eq_true _ _).mpr ⟨free,(part.inside _ he).2⟩⟩

theorem Routing.refill (g : Routing T y P A (L++R)) (part : WireBatch C f L R)
    (nd : xs.Nodup) (sub : xs ⊆ points T B C)
    (src : M.map Prod.fst=xs.map (Prod.mk f)) (dst : M.map Prod.snd=L.map Prod.snd)
    (fresh : ∀ x∈xs, ∀ v∈L.map Prod.snd, CanSend T y P B (f,x) v)
    (keep : ∀ e∈R, CanSend T y P A e.1 e.2 → CanSend T y P B e.1 e.2) :
    Routing T y P B (M++R) := by
  have old := g.sources
  rw [List.map_append] at old
  have same : (M++R).map Prod.snd=(L++R).map Prod.snd := by simp only [List.map_append,dst]
  refine ⟨?_,same.symm ▸ g.unique,fun t => by rw [same,g.cover],?_⟩
  · rw [List.map_append,src]
    refine nodup_append_iff.mpr ⟨List.pairwise_map.mpr (nd.imp ?_),(nodup_append_iff.mp old).2.1,?_⟩
    · exact fun ne eq => ne (congrArg Prod.snd eq)
    · rintro a ma b mb rfl
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ma
      obtain ⟨e,he,eq⟩ := List.mem_map.mp mb
      apply part.outside e he
      rw [eq]
      exact ⟨rfl,((Bool.and_eq_true _ _).mp (List.mem_filter.mp (sub hx)).2).2⟩
  · intro e he
    rcases List.mem_append.mp he with m|m
    · have a : e.1∈xs.map (Prod.mk f) := src ▸ List.mem_map.mpr ⟨_,m,rfl⟩
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp a
      rw [← eq]
      exact fresh _ hx _ (by rw [← dst]; exact List.mem_map.mpr ⟨_,m,rfl⟩)
    · exact keep e m (g.send _ (List.mem_append_right _ m))

theorem batch_price (T : RootedTree) (u : Nat) (L : List Wire)
    (eq : ∀ e∈L, T.cutTree.distance e.1.2 e.2 =
      T.cutTree.distance u e.1.2+T.cutTree.distance u e.2) :
    travel T L=weight (T.cutTree.distance u) (origins L) +
      weight (T.cutTree.distance u) (L.map Prod.snd) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    have a := eq _ (.head _)
    have b := ih fun _ m => eq _ (.tail _ m)
    simp only [travel,origins,weight,List.map_cons,List.sum_cons,spanFee] at b ⊢
    omega

theorem match_batch (f : Bool) (len : xs.length=L.length) :
    ∃ M : List Wire, M.map Prod.fst=xs.map (Prod.mk f) ∧
      M.map Prod.snd=L.map Prod.snd ∧ origins M=xs := by
  obtain ⟨M,ms,md⟩ := match_wires (l:=xs.map (Prod.mk f)) (t:=L.map Prod.snd) (by simp [len])
  exact ⟨M,ms,md,by simp [origins,ms,Function.comp_def]⟩

#print axioms Routing.batch
#print axioms WireBatch.used
#print axioms Routing.refill
#print axioms batch_price
#print axioms match_batch

end P2775Temporal
