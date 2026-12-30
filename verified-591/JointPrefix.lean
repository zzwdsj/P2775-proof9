import PricePrefix
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

variable {xs pay rest : List Nat} {f : Nat → Nat} {o t b : Bins} {V : Nat → Prop}

theorem charge_sum (f v : Nat → Nat) (xs : List Nat) (a : Nat) :
    weight (fun x => f x + credit id a (v x)) xs =
    weight f xs + weight (credit id a) (xs.map v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [weight,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem Indexed.replace (g : Indexed f V xs) (p : xs.Perm (pay++rest))
    (v : Nat → Nat) (shift : ∀ i j, f i≤f j → v j≤v i+(f j-f i)) :
    let best := xs.take pay.length
    pay.length≤xs.length ∧ weight f best≤weight f pay ∧
    Cheaper (rest.map v) ((xs.drop pay.length).map v) (weight f pay-weight f best) := by
  have len := p.length_eq
  rw [List.length_append] at len
  have le := perm_prefix g.order p
  refine ⟨by omega,le,⟨by simp; omega,fun a => ?_⟩⟩
  have ord : xs.Pairwise (fun i j =>
      f i+credit id a (v i) ≤ f j+credit id a (v j)) :=
    g.order.imp (by
      intro i j h
      have := shift _ _ h
      simp only [credit,id]
      omega)
  have h := perm_prefix (f:=fun x => f x+credit id a (v x)) ord p
  rw [charge_sum,charge_sum] at h
  have eq : weight (credit id a) (((xs.take pay.length)++(xs.drop pay.length)).map v) =
      weight (credit id a) ((pay++rest).map v) := by
    rw [List.take_append_drop]
    exact weight_perm (p.map v) _
  rw [List.map_append,List.map_append,weight_append,weight_append] at eq
  omega

structure Counts where
  cg : Nat
  cs : Nat
  cy : Nat

def Bins.counts (b : Bins) : Counts := ⟨b.G.length,b.S.length,b.Y.length⟩
def Bins.first (b : Bins) (k : Counts) : Bins := ⟨b.G.take k.cg,b.S.take k.cs,b.Y.take k.cy⟩
def Bins.after (b : Bins) (k : Counts) : Bins := ⟨b.G.drop k.cg,b.S.drop k.cs,b.Y.drop k.cy⟩
def Bins.fits (b : Bins) (k : Counts) := k.cg≤b.G.length ∧ k.cs≤b.S.length ∧ k.cy≤b.Y.length
def Bins.fee (b : Bins) (T : RootedTree) (y s : Nat) :=
  weight (T.cutTree.distance (ascent T y 1)) b.G + weight (T.cutTree.distance s) b.S +
    weight (T.cutTree.distance (ascent T y 1)) b.Y

structure Draw (o b t : Bins) : Prop where
  peer : o.G.Perm (b.G++t.G)
  other : o.S.Perm (b.S++t.S)
  turn : o.Y.Perm (b.Y++t.Y)

theorem first_draw (o : Bins) (k : Counts) : Draw o (o.first k) (o.after k) := by
  constructor <;> simp [Bins.first,Bins.after]

theorem first_counts {k : Counts} (fit : o.fits k) : (o.first k).counts=k := by
  simp only [Bins.first,Bins.counts,List.length_take,Nat.min_eq_left fit.1,
    Nat.min_eq_left fit.2.1,Nat.min_eq_left fit.2.2]

def tariffs (T : RootedTree) (y s h : Nat) (t : Bins) (ls : List Nat) (f : Bool) :=
  (t.prices T y s h).row h ls f

theorem Inventory.reduce (inv : Inventory T y s h A o) (draw : Draw o b t)
    (ls : List Nat) (a l : Nat)
    (ra : a≤(tariffs T y s h t ls true).length) (rl : l≤(tariffs T y s h t ls false).length) :
    let k := b.counts
    let r := tariffs T y s h (o.after k) ls
    o.fits k ∧ a≤(r true).length ∧ l≤(r false).length ∧
    (o.first k).fee T y s + bill (r true) a + bill (r false) l ≤
      b.fee T y s + bill (tariffs T y s h t ls true) a + bill (tariffs T y s h t ls false) l := by
  let v := fun x => T.cutTree.distance (ascent T y 1) x + (h-1)
  obtain ⟨cg,pg,g⟩ := inv.peer.replace draw.peer v (by unfold v; intros; omega)
  obtain ⟨cs,ps,z⟩ := inv.other.replace draw.other (T.cutTree.distance s) (by intros; omega)
  obtain ⟨cy,py,w⟩ := inv.turn.replace draw.turn v (by unfold v; intros; omega)
  refine ⟨⟨cg,cs,cy⟩,?_⟩
  have both := g.add z
  let eg := weight (T.cutTree.distance (ascent T y 1)) b.G -
    weight (T.cutTree.distance (ascent T y 1)) (o.G.take b.G.length)
  let es := weight (T.cutTree.distance s) b.S - weight (T.cutTree.distance s) (o.S.take b.S.length)
  let ey := weight (T.cutTree.distance (ascent T y 1)) b.Y -
    weight (T.cutTree.distance (ascent T y 1)) (o.Y.take b.Y.length)
  have each (f : Bool) : Cheaper (tariffs T y s h t ls f)
      (tariffs T y s h (o.after b.counts) ls f)
      ((if f then eg+es else 0) + ((if (ls≠[] ↔ f=true) then ey else 0)+0)) := by
    apply Cheaper.add
    · cases f
      · exact Cheaper.keep [] 0
      · exact both
    · apply Cheaper.add
      · unfold Bins.turn
        split
        · exact w
        · exact Cheaper.keep [] 0
      · exact Cheaper.keep _ 0
  have x := (each true).prefix ra
  have z := (each false).prefix rl
  refine ⟨(each true).size ▸ ra,(each false).size ▸ rl,?_⟩
  cases ls <;> simp only [ne_eq,not_true_eq_false,List.cons_ne_nil,not_false_eq_true,
    Bool.false_eq_true,iff_true,iff_false,if_true,if_false,Bins.fee,Bins.first,Bins.counts,
    eg,es,ey] at x z ⊢ <;> omega

#print axioms charge_sum
#print axioms Indexed.replace
#print axioms first_draw
#print axioms first_counts
#print axioms Inventory.reduce

end P2775Temporal
