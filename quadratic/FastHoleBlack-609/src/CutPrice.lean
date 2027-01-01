import CutRebuild
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}
variable {R U K I F : List Wire} {D : Holes}

def depthSum (T : RootedTree) (s : Nat) (l : List Supply) :=
  weight (T.cutTree.distance s) (l.map Prod.snd)

def rearPrice (T : RootedTree) (s : Nat) (R : List Wire) (a l : List Supply) (c : List Nat) :=
  travel T R + depthSum T s a + depthSum T s l + weight (T.cutTree.distance s) c

def frontPrice (T : RootedTree) (s : Nat) (F : List Wire) (u k : List Nat) (i : List Supply) :=
  travel T F + weight (T.cutTree.distance (T.par s)) u +
    weight (T.cutTree.distance (T.par s)) k + depthSum T (T.par s) i

theorem travel_append (T : RootedTree) (L M : List Wire) :
    travel T (L++M)=travel T L+travel T M := by rw [travel,List.map_append,sum_join]; rfl

theorem wire_cost (T : RootedTree) (s w : Nat) (L : List Wire)
    (eq : ∀ e∈L, T.cutTree.distance e.1.2 e.2 =
      T.cutTree.distance s e.1.2+1+T.cutTree.distance w e.2) :
    travel T L=depthSum T s (L.map Prod.fst) + L.length + weight (T.cutTree.distance w) (L.map Prod.snd) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    have he := eq e (.head _)
    have tail := ih fun f m => eq f (.tail _ m)
    simp only [travel,List.map_cons,List.sum_cons,depthSum,weight,List.length_cons,spanFee] at tail ⊢
    omega

theorem Axis.out_cost (d : Axis T y s h)
    (rule : ∀ e∈L, level T y e.1.2≤h ∧ h<level T y e.2) :
    travel T L=depthSum T s (L.map Prod.fst) + L.length +
      weight (T.cutTree.distance (T.par s)) (L.map Prod.snd) := by
  apply wire_cost
  intro e he
  have := rule e he
  exact crossing_distance d.vs d.ne (by rw [d.proj]; omega) (by rw [d.proj]; omega)

theorem Axis.in_cost (d : Axis T y s h)
    (rule : ∀ e∈L, h<level T y e.1.2 ∧ level T y e.2≤h) :
    travel T L=depthSum T (T.par s) (L.map Prod.fst) + L.length +
      weight (T.cutTree.distance s) (L.map Prod.snd) := by
  apply wire_cost
  intro e he
  have := rule e he
  have cross := crossing_distance (x:=e.2) (y:=e.1.2) d.vs d.ne
    (by rw [d.proj]; omega) (by rw [d.proj]; omega)
  rw [show T.cutTree.distance e.1.2 e.2=T.cutTree.distance e.2 e.1.2 from dist_symm _ _ _]
  omega

theorem Axis.price (d : Axis T y s h) (b : Blocks T y s h P R U K I F) :
    travel T (laid R U K I F) =
    rearPrice T s R (U.map Prod.fst) (K.map Prod.fst) (I.map Prod.snd) +
      (U.length+K.length+I.length) +
      frontPrice T s F (U.map Prod.snd) (K.map Prod.snd) (I.map Prod.fst) := by
  have op := d.out_cost (L:=U) fun e m => ⟨(b.openOut e m).1,(b.openOut e m).2.1⟩
  have lk := d.out_cost (L:=K) fun e m => ⟨(b.waitOut e m).1,(b.waitOut e m).2.1⟩
  have bk := d.in_cost b.backIn
  simp only [laid,travel_append,rearPrice,frontPrice]
  omega

def RearCost (T : RootedTree) (y s h : Nat) (P : List ParkEntry) (A : Holes) (a l c p : Nat) :=
  ∃ R u k i, RearPlan T y h P A R u k i ∧ u.length=a ∧ k.length=l ∧ i.length=c ∧
    rearPrice T s R u k i=p

def FrontCost (T : RootedTree) (s : Nat) (Q : List ParkEntry) (B : Holes) (a l c p : Nat) :=
  ∃ F u k i, FrontPlan T s Q B F u k i ∧ u.length=a ∧ k.length=l ∧ i.length=c ∧
    frontPrice T s F u k i=p

theorem Divide.restore {l c p f}
    (d : Divide T y s h P Q) (eq : ∀ x, 0<level T s x → A x=B x)
    (rear : RearCost T y s h P A a l c p) (front : FrontCost T s Q B a l c f) :
    ExactRoute T.cutTree (ascent T y) (T.dep y) (joinStops h P Q) A (p+(a+l+c)+f) := by
  obtain ⟨R,u,k,i,r,ua,kl,ic,rfl⟩ := rear
  obtain ⟨F,v,t,j,g,va,tl,jc,rfl⟩ := front
  obtain ⟨U,e1,e2⟩ := match_wires (ua.trans va.symm)
  obtain ⟨K,e3,e4⟩ := match_wires (kl.trans tl.symm)
  obtain ⟨I,e5,e6⟩ := match_wires (jc.trans ic.symm)
  have both : Both T y s h P Q A B R U K I F := by
    rw [Both,e1,e2,e3,e4,e5,e6]
    exact ⟨r,g⟩
  refine exact_tagged.mpr ⟨_,d.rebuild both eq,?_⟩
  rw [d.price (d.blocks both),e1,e2,e3,e4,e5,e6]
  rw [← e1,List.length_map] at ua
  rw [← e3,List.length_map] at kl
  rw [← e5,List.length_map] at jc
  omega

-- CHECKPOINT Axis.price 精确分解两边距离及第一边 a+l+c。Divide.restore 只按三项数量把独立的 RearCost、FrontCost 接回 ExactRoute。
#print axioms Axis.price
#print axioms Divide.restore
end P2775Temporal
