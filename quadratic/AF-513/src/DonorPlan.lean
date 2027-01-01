import DonorMap
import ArithmeticInterface
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s v z x j a l c p : Nat} {A B : Holes} {Q : List ParkEntry}

variable {F : List Wire} {u k : List Nat} {i : List Supply}

def seeded (A : Holes) (w v : Nat) := shift A (v,w)

theorem seeded_lender {w : Nat} (hv : A v=true) (pv : 0<level T s v)
    (hz : A z=true) (hw : A w=false) {b : Supply} (h : Lender T s (seeded A w v) b) :
    Lender T s (seeded A w z) (exchange v z b) := by
  rcases b with ⟨_|_,y⟩
  all_goals simp [Lender,seeded,shift,exchange] at h ⊢
  split <;> simp_all <;> grind
#print axioms seeded_lender
theorem seeded_front {w : Nat} (hv : A v=true) (pv : 0<level T s v)
    (hz : A z=true) (hw : A w=false) {b : Supply} (h : FromFront T s Q (seeded A w v) b x) :
    FromFront T s Q (seeded A w z) (exchange v z b) x := by
  rcases b with ⟨_|_,y⟩
  · have r := seeded_lender hv pv hz hw (b:=(false,y)) ⟨rfl,h.2⟩
    refine ⟨r.2.2,?_⟩
    simp only [CanSend,r.1,Bool.false_eq_true,↓reduceIte]
    exact r.2
  · simp only [FromFront,CanSend,exchange,Prod.mk.injEq,Bool.true_eq_false,false_and,
      ↓reduceIte] at h ⊢
    exact ⟨h.1,Or.inr (h.2.1.resolve_left (fun a => a.2 h.1)),h.2.2⟩
#print axioms seeded_front
theorem FrontPlan.change (g : FrontPlan T s Q (seeded A (T.par s) v) F u k i)
    (hv : A v=true) (pv : 0<level T s v) (hz : A z=true) (hw : A (T.par s)=false) :
    FrontPlan T s Q (seeded A (T.par s) z) (F.map (changeWire v z)) u k
      (i.map (exchange v z)) := by
  refine ⟨?_,?_,?_,?_,g.waitFor⟩
  · have n : ((i ++ F.map Prod.fst).map (exchange v z)).Nodup :=
      List.pairwise_map.mpr (g.distinct.imp fun h e => h (exchange_inj e))
    simpa only [List.map_append,List.map_map,Function.comp_def,changeWire] using n
  · simpa only [List.map_map,Function.comp_def,changeWire] using g.tasks
  · intro e m
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    exact seeded_front hv pv hz hw (g.pair q hq)
  · intro b m
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    exact seeded_lender hv pv hz hw (g.borrow q hq)
#print axioms FrontPlan.change
theorem FrontPlan.no_donor (g : FrontPlan T s Q (seeded A (T.par s) v) F u k i) :
    (false,v) ∉ i ++ F.map Prod.fst := by
  intro h
  rcases List.mem_append.mp h with m|m
  · simpa [seeded,shift] using (g.borrow _ m).2.1
  · obtain ⟨e,he,eq⟩ := List.mem_map.mp m
    have h' := (g.pair _ he).2
    simp [eq,CanSend,seeded,shift] at h'
#print axioms FrontPlan.no_donor
def loanWires (w : Nat) (i : List Supply) : List Wire := i.map fun b => (b,w)

theorem loanWires_cost (T : RootedTree) (w : Nat) (i : List Supply) :
    travel T (loanWires w i)=depthSum T w i := by
  induction i with
  | nil => rfl
  | cons b i ih =>
    change T.cutTree.distance b.2 w + travel T (loanWires w i) =
      T.cutTree.distance w b.2 + depthSum T w i
    rw [ih,show T.cutTree.distance b.2 w=T.cutTree.distance w b.2 from dist_symm _ _ _]
#print axioms loanWires_cost
theorem FrontPlan.exchange_fee (g : FrontPlan T s Q (seeded A (T.par s) v) F u k i) (z : Nat) :
    frontPrice T s (F.map (changeWire v z)) u k (i.map (exchange v z)) ≤
      frontPrice T s F u k i + T.cutTree.distance v z := by
  have eq : (loanWires (T.par s) i ++ F).map Prod.fst=i ++ F.map Prod.fst := by
    simp [loanWires,List.map_map,Function.comp_def]
  have bound := exchange_bill T v z (loanWires (T.par s) i ++ F)
    (by rw [eq]; exact g.distinct) (by rw [eq]; exact g.no_donor)
  have ch : (loanWires (T.par s) i).map (changeWire v z)=
      loanWires (T.par s) (i.map (exchange v z)) := by
    simp [loanWires,List.map_map,Function.comp_def,changeWire]
  rw [List.map_append,ch,travel_append,travel_append,loanWires_cost,loanWires_cost] at bound
  unfold frontPrice
  omega
#print axioms FrontPlan.exchange_fee
end P2775Temporal
