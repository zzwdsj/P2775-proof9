import StationBins
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

def relFlag (h : Nat) (ls : List Nat) (flag : Bool) (i : Nat) :=
  decide ((i<h ∧ h∈ls) ↔ flag=true)

def relPoints (T : RootedTree) (y h : Nat) (P : List ParkEntry) (flag : Bool) :=
  (taskVertices (ascent T y) h P).filter (fun x => relFlag h (layers P) flag (level T y x))

def relPrices (h : Nat) (ls : List Nat) (flag : Bool) :=
  let keep := relFlag h ls flag
  ((List.range' 1 h).filter keep).map (fun i => h-i) ++
    (ls.filter keep).map (fun i => 1+(h-i))

theorem rel_mem (T : RootedTree) (y h : Nat) (P : List ParkEntry) (flag : Bool) (x : Nat) :
    x∈relPoints T y h P flag ↔ Before T y h P x ∧ ((level T y x<h ∧ h∈layers P) ↔ flag=true) := by
  rw [relPoints,List.mem_filter,relFlag,decide_eq_true_eq]
  simp [taskVertices,Before,mainRange_mem]

theorem rel_nd (ax : Axis T y s h) (pk : Good T y P) (flag : Bool) :
    (relPoints T y h P flag).Nodup := by
  apply List.filter_sublist.nodup
  have big := taskVertices_nodup (ascent_spine ax.vy) pk
  rw [taskVertices,nodup_append_iff] at big ⊢
  refine ⟨(List.nodup_cons.mp (mainWalk_nodup (ascent_spine ax.vy) 0 h
    (by have := ax.bound; omega))).2,big.2.1,?_⟩
  intro x mx
  obtain ⟨i,lo,hi,rfl⟩ := mainRange_mem.mp mx
  exact big.2.2 _ (mainRange_mem.mpr ⟨i,lo,by have := ax.bound; omega,rfl⟩)

theorem filter_price {α β : Type} {xs : List α} (f : α → β) (g : α → Nat)
    (p : β → Nat) (e : β → Nat) (test : Nat → Bool) (bill : Nat → Nat)
    (ok : ∀ x∈xs, p (f x)=g x ∧ e (f x)=bill (g x)) :
    ((xs.map f).filter (fun z => test (p z))).map e =
      ((xs.map g).filter test).map bill := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ok x (.head _)
    have tail := ih (fun z hz => ok z (.tail _ hz))
    simp only [List.map_cons,List.filter_cons,a]
    split <;> simp only [List.map_cons,b,tail]

theorem rel_cost (ax : Axis T y s h) (pk : Good T y P) (low : ∀ e∈P, e.1≤h) (flag : Bool) :
    (relPoints T y h P flag).map (T.cutTree.distance s)=relPrices h (layers P) flag := by
  have center := filter_price (xs:=List.range' 1 h) (ascent T y) id (level T y)
    (T.cutTree.distance s) (relFlag h (layers P) flag) (fun i => h-i) (by
      intro i mi
      have hi := List.mem_range'.mp mi
      have le : i≤h := by omega
      exact ⟨spine_project (ascent_spine ax.vy) (Nat.le_trans le ax.bound),ax.center_depth le⟩)
  rw [List.map_id] at center
  unfold relPoints taskVertices mainRange relPrices
  rw [List.filter_append,List.map_append,center]
  exact congrArg (_ ++ ·) (filter_price (xs:=P) Prod.snd Prod.fst (level T y)
    (T.cutTree.distance s) (relFlag h (layers P) flag) (fun i => 1+(h-i)) (fun e m =>
      ⟨parking_projection (ascent_spine ax.vy) (pk.1 _ m).2,ax.park_depth (low _ m) (pk.1 _ m).2⟩))

#print axioms rel_mem
#print axioms rel_nd
#print axioms filter_price
#print axioms rel_cost

end P2775Temporal
