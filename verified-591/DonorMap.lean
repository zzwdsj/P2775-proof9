import TaggedRoute
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s v z x j a l c p : Nat} {A B : Holes} {Q : List ParkEntry}

def exchange (v z : Nat) (b : Supply) : Supply :=
  if b=(false,z) then (false,v) else if b=(false,v) then (false,z) else b

theorem exchange_inj {b d : Supply} (e : exchange v z b=exchange v z d) : b=d := by
  have rev : ∀ q, exchange v z (exchange v z q)=q := by
    intro q
    unfold exchange
    split <;> split <;> simp_all <;> grind
  exact (rev b).symm.trans ((congrArg (exchange v z) e).trans (rev d))
#print axioms exchange_inj
def changeWire (v z : Nat) (e : Wire) : Wire := (exchange v z e.1,e.2)

theorem exchange_bill (T : RootedTree) (v z : Nat) (F : List Wire)
    (nd : (F.map Prod.fst).Nodup) (absent : (false,v) ∉ F.map Prod.fst) :
    travel T (F.map (changeWire v z)) ≤ travel T F + T.cutTree.distance v z := by
  induction F with
  | nil => simp [travel]
  | cons e F ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    change T.cutTree.distance (exchange v z e.1).2 e.2 + travel T (F.map (changeWire v z)) ≤
      T.cutTree.distance e.1.2 e.2 + travel T F + T.cutTree.distance v z
    by_cases eq : e.1=(false,z)
    · have same : F.map (changeWire v z)=F := by
        refine (List.map_congr_left (g:=id) (l:=F) ?_).trans (List.map_id _)
        intro q h
        have m := List.mem_map_of_mem (f:=Prod.fst) h
        have nv : q.1≠(false,v) := fun a => absent.2 (a ▸ m)
        have nz : q.1≠(false,z) := fun a => nd.1 ((a.trans eq.symm) ▸ m)
        simp [changeWire,exchange,nv,nz]
      rw [same,eq]
      simp only [exchange,ite_true]
      have tri : T.cutTree.distance v e.2 ≤ T.cutTree.distance v z + T.cutTree.distance z e.2 :=
        dist_triangle _ _ _ _
      omega
    · rw [show exchange v z e.1=e.1 by simp [exchange,eq,Ne.symm absent.1]]
      have := ih nd.2 absent.2
      omega
#print axioms exchange_bill
theorem spine_offset (vs : T.valid s) (hj : j ≤ level T s v) :
    T.cutTree.distance s v = j + T.cutTree.distance (ascent T s j) v := by
  have sp := ascent_spine vs
  have bd : level T s v ≤ T.dep s := by
    have h := project_bound T.cutTree.cuts s (ascent T s (T.dep s)) v
    have e : dist T.cutTree.cuts s (ascent T s (T.dep s))=T.dep s :=
      by simpa using sp.geodesic 0 (T.dep s) (by omega) (by omega)
    rw [e] at h; exact h
  induction j with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih =>
    have step := (projection_branch sp (j:=i+1) (by omega) (by omega) v).mp hj
    change T.cutTree.distance (ascent T s i) v =
      T.cutTree.distance (ascent T s (i+1)) v + 1 at step
    rw [ih (by omega),step]
    omega
#print axioms spine_offset
end P2775Temporal
