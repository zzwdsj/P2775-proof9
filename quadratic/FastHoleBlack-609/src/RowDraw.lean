import FrontSchedule
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

structure Receipt where
  layer : Layer
  pick : Pick
  supply : List Nat
  give : List Nat

def charge (T : RootedTree) (s : Nat) (D : List Nat) := weight (T.cutTree.distance (T.par s)) D
def raw (r : Layer) (p : Pick) := (r.side.take (p.m+ds r p)).sum + p.give*(r.idx-1)

structure Drawn (T : RootedTree) (s : Nat) (A : Holes) (t : EntryState) (e : Receipt) : Prop where
  size : e.supply.length=own e.layer t e.pick+e.pick.m
  count : e.give.length=e.pick.give
  unique : (e.supply++e.give).Nodup
  whereAt : ∀ x∈e.supply++e.give, level T s x=e.layer.idx
  real : ∀ x∈e.give, A x=true
  available : ∀ x∈e.supply, A x=true ∨ (x=T.par s ∧ e.layer.idx=1 ∧ t.need=true)
  price : weight (radial T s) e.supply+charge T s e.give=raw e.layer e.pick
  side : 0<e.pick.m → ∃ x∈e.supply, x∈sideHoles T s A e.layer.idx

theorem side_charge (vs : T.valid s) (lo : 0<i) {D : List Nat}
    (h : ∀ x∈D, level T s x=i) :
    charge T s D = weight (radial T s) D+D.length*(i-1) := by
  induction D with
  | nil => simp [charge,weight]
  | cons x D ih =>
    have e := h x (.head _)
    have bill := donor_distance vs (v:=x) (by omega)
    rw [e,show T.cutTree.distance x (T.par s)=T.cutTree.distance (T.par s) x from dist_symm _ _ _] at bill
    have r := ih (fun z m => h z (.tail _ m))
    simp only [charge,weight,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at r ⊢
    omega
#print axioms side_charge

theorem row_draw (vs : T.valid s) (va : ValidHoles T.cutTree A) (lo : 0<i) (hi : i≤T.dep s)
    (g : Legal (row T s A i) t p) :
    ∃ U D, Drawn T s A t ⟨row T s A i,p,U,D⟩ := by
  obtain ⟨U,D,hu,hd,nd,sub,sum⟩ := side_draw va g.capacity
  have takeSide : 0<p.m → ∃ x∈U, x∈sideHoles T s A i := by
    intro pm
    have ex : ∃ x, x∈U := by
      cases U with
      | nil => simp at hu; omega
      | cons x xs => exact ⟨x,.head _⟩
    obtain ⟨x,hx⟩ := ex
    exact ⟨x,hx,sub (List.mem_append_left _ hx)⟩
  have idx := side_index va s i
  have atU (x) (hx : x∈U) := (idx.mem x).mp (sub (List.mem_append_left _ hx))
  have atD (x) (hx : x∈D) := (idx.mem x).mp (sub (List.mem_append_right _ hx))
  have price := side_charge vs lo (D:=D) (fun x m => (atD x m).2.1)
  have cen := center_level vs hi
  have absent : ascent T s i∉U++D := fun m => ((idx.mem _).mp (sub m)).2.2 rfl
  have one : p.give≤1 := Nat.le_trans g.debit (by cases t.need <;> decide)
  have zero : weight (radial T s) (ascent T s i::U)=weight (radial T s) U := by
    simp [weight,cen.2]
  have bonus : charge T s (ascent T s i::D)=charge T s D+(i-1) := by
    rw [side_charge vs lo (D:=ascent T s i::D) (by
      intro z m
      rcases List.mem_cons.mp m with rfl|m
      · exact cen.1
      · exact (atD z m).2.1)]
    simp only [weight,List.map_cons,List.sum_cons,cen.2,List.length_cons,Nat.succ_mul]
    unfold weight at price
    omega
  have keep : ∀ x∈U, A x=true ∨ (x=T.par s ∧ i=1 ∧ t.need=true) := fun x m => .inl (atU x m).1
  have free : ∀ x∈D, A x=true := fun x m => (atD x m).1
  have loc : ∀ x∈U++D, level T s x=i := fun x m => ((idx.mem x).mp (sub m)).2.1
  have all := List.nodup_cons.mpr ⟨absent,nd⟩
  have every : ∀ x∈ascent T s i::(U++D), level T s x=i := by
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact cen.1
    · exact loc _ m
  by_cases donate : A (ascent T s i)=true ∧ p.give=1
  · have m := List.perm_middle (a:=ascent T s i) (l₁:=U) (l₂:=D)
    have len : D.length=0 := by simpa [ds,dc,row,donate.1] using hd
    refine ⟨U,ascent T s i::D,?_,?_,m.nodup_iff.mpr all,
      fun x h => every x (m.mem_iff.mp h),?_,keep,?_,takeSide⟩
    · simp [own,dc,row,donate.1,donate.2,hu]
    · simp [len,donate.2]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact donate.1
      · exact free _ h
    · change weight _ U+charge T s (ascent T s i::D)=raw (row T s A i) p
      rw [bonus,raw,show (row T s A i).idx=i from rfl,← sum]
      rw [len,Nat.zero_mul] at price
      rw [donate.2,Nat.one_mul]
      omega
  have dc0 : dc (row T s A i) p=0 := by
    simp only [dc,row]
    split
    · rename_i eq
      have ne : p.give≠1 := fun h => donate ⟨eq,h⟩
      omega
    · rfl
  have len : D.length=p.give := by rw [hd,ds,dc0,Nat.sub_zero]
  have bill : weight (radial T s) U+charge T s D=raw (row T s A i) p := by
    rw [raw,show (row T s A i).idx=i from rfl,← sum,price,len,Nat.add_assoc]
  by_cases haveC : A (ascent T s i)=true ∨ i=1 ∧ t.need=true
  · refine ⟨ascent T s i::U,D,?_,len,all,every,free,?_,?_,?_⟩
    · change (ascent T s i::U).length=own (row T s A i) t p+p.m
      rw [own,dc0]
      simp [row,haveC,hu,Nat.add_comm]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact haveC.imp_right (fun h => ⟨by rw [show i=1 from h.1]; rfl,h⟩)
      · exact keep _ h
    · exact zero ▸ bill
    · intro pm
      obtain ⟨x,m,b⟩ := takeSide pm
      exact ⟨x,.tail _ m,b⟩
  · refine ⟨U,D,?_,len,nd,loc,free,keep,bill,takeSide⟩
    simp only [own,row,if_neg haveC,Nat.zero_sub,Nat.zero_add,hu]
#print axioms row_draw

end Scan
end P2775Temporal
