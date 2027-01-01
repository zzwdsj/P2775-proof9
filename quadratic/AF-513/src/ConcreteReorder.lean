import TreePath

namespace P2775Concrete
open P2775Tree P2775Staged P2775Trace P2775Global

-- Exact unit slides: Trace's exchange is restricted to a single
-- original edge. Robot moves use the same edge relation. No macro
-- exchange is silently treated as one elementary operation.
def Primitive (T : CutTree) := Trace T.distance (fun _ x y=>T.edge x y) T.edge

def Indexed (path : Nat→Nat) (i : Nat) (l : List Nat) : Prop :=
  ∀ k, k<l.length → l.getD k 0=path (i+k+1)

def complement (a : Holes) : Holes := fun x => !a x

theorem complement_involutive (a : Holes) : complement (complement a)=a := by
  funext x; simp [complement]

theorem complement_shift (a : Holes) {x y : Nat} (hne : x≠y) :
    complement (shift a (x,y))=P2775Reorder.slide (complement a) y x := by
  funext z
  by_cases hx : z=x <;> by_cases hy : z=y <;>
    simp_all [complement,shift,P2775Reorder.slide]

def asBoard (i : Nat) (w : World) : P2775Reorder.Board :=
  ⟨i,complement w.holes⟩

def asWorld (path : Nat→Nat) (w : P2775Reorder.Board) : World :=
  ⟨path w.index,complement w.occ⟩

theorem lift_primitive {T : CutTree} {path proj : Nat→Nat} {o l s t}
    (h : Primitive T o l s t) :
    ∀ i, s.robot=path i → Indexed path i l →
    (∀ k, i≤k → k≤i+l.length → proj (path k)=k) →
      P2775Reorder.Legal (P2775Reorder.Obstacle path T.edge)
        (P2775Reorder.Robot path proj T.edge) o l.length (asBoard i s)
        (asBoard (i+l.length) t) := by
  induction h with
  | nil w =>
    intro i hi hidx hp
    simpa using P2775Reorder.Legal.nil (asBoard i w)
  | @exchange r a e o l w hne h1 h2 hu hv he tail ih =>
    intro i hcur hidx hproj
    have ho : P2775Reorder.Obstacle path T.edge (asBoard i ⟨r,a⟩)
          (asBoard i ⟨r,shift a e⟩) := by
      refine ⟨e.2,e.1,CutTree.edge_symm he,Ne.symm hne,?_,?_,?_,?_,?_⟩
      · exact hcur ▸ h2
      · exact hcur ▸ h1
      · simp [asBoard,complement,hv]
      · simp [asBoard,complement,hu]
      · simp [asBoard,complement_shift a hne]
    have hh := P2775Reorder.Legal.obstacle ho (ih i hcur hidx hproj)
    have he' : T.distance e.1 e.2=1 := he.2.2
    rw [he']
    simpa [Nat.add_comm] using hh
  | @robot r v a o l w hedge h1 h2 tail ih =>
    intro i hcur hidx hproj
    have hv : v=path (i+1) := by
      have h := hidx 0 (by simp)
      simpa using h
    have hidx' : Indexed path (i+1) l := by
      intro k hk
      have hx := hidx (k+1) (by simp; omega)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hx
    have hproj' : ∀ k, i+1≤k → k≤i+1+l.length → proj (path k)=k := by
      intro k hlow hhi
      exact hproj k (by omega) (by simp; omega)
    have hm : P2775Reorder.Robot path proj T.edge (asBoard i ⟨r,a⟩)
        (asBoard (i+1) ⟨v,a⟩) := by
      refine ⟨?_,hproj i (by omega) (by omega),hproj (i+1) (by omega) (by simp),?_,rfl⟩
      · change T.edge (path i) (path (i+1))
        change r=path i at hcur
        rw [←hcur,←hv]; exact hedge
      · simp [asBoard,complement,←hv,h2]
    have hh := P2775Reorder.Legal.robot hm (ih (i+1) hv hidx' hproj')
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem future_obstacle {T : CutTree} {path proj : Nat→Nat} {a b}
    (h : P2775Reorder.Future path proj T.edge a b) :
    P2775Reorder.Obstacle path T.edge a b := by
  rcases h with ⟨x,y,he,hxy,hp,hq,hx,hy,h1,h2,hb⟩
  exact ⟨x,y,he,hxy,hx,hy,h1,h2,hb⟩

theorem past_obstacle {T : CutTree} {path proj : Nat→Nat} {a b}
    (h : P2775Reorder.Past path proj T.edge a b) :
    P2775Reorder.Obstacle path T.edge a b := by
  rcases h with ⟨x,y,he,hxy,hp,hq,hx,hy,h1,h2,hb⟩
  exact ⟨x,y,he,hxy,hx,hy,h1,h2,hb⟩

theorem run_stationary {T : CutTree} {path : Nat→Nat}
    {R : P2775Reorder.Rel P2775Reorder.Board}
    (classify : ∀ a b, R a b → P2775Reorder.Obstacle path T.edge a b)
    {n a b} (h : P2775Reorder.Run R n a b) :
    a.index=b.index ∧ Primitive T n [] (asWorld path a) (asWorld path b) := by
  induction h with
  | nil a => exact ⟨rfl,.nil _⟩
  | @cons n a u b hstep tail ih =>
    rcases classify a u hstep with ⟨x,y,he,hxy,hx,hy,h1,h2,rfl⟩
    have hidx : a.index=b.index := ih.1
    have ih' := ih.2
    change Primitive T n [] ⟨path a.index,complement (P2775Reorder.slide a.occ x y)⟩ (asWorld path b) at ih'
    have eq : complement (P2775Reorder.slide a.occ x y)=shift (complement a.occ) (y,x) := by
      funext z
      by_cases hx' : z=x <;> by_cases hy' : z=y <;>
        simp_all [complement,shift,P2775Reorder.slide]
    rw [eq] at ih'
    have hh := Trace.exchange (d:=T.distance) (adj:=T.edge) (e:=(y,x))
      (Ne.symm hxy) hy hx (by simp [complement,h2]) (by simp [complement,h1])
      (CutTree.edge_symm he) ih'
    have hdist : T.distance y x=1 := (CutTree.edge_symm he).2.2
    rw [hdist] at hh
    exact ⟨hidx,by simpa [Nat.add_comm,asWorld] using hh⟩

theorem getD_end {adj : Nat→Nat→Prop} {r l t} (h : Walk adj r l t) :
    (r::l).getD l.length t=t := by
  induction h with
  | nil r => simp
  | cons edge tail ih => simpa using ih

theorem indexed_spine (r : Nat) (l : List Nat) (t : Nat) :
    Indexed (fun i => (r::l).getD i t) 0 l := by
  intro k hk
  simp only [Nat.zero_add,List.getD_cons_succ]
  exact getD_independent l k 0 t hk

theorem straight_primitive {T : CutTree} {o l s t}
    (h : Primitive T o l s t) (hr : T.valid s.robot)
    (free : s.holes s.robot=true) (nd : (s.robot::l).Nodup) :
    ∃ i j a, i+j=o ∧
      Primitive T i [] s ⟨s.robot,a⟩ ∧
      Primitive T 0 l ⟨s.robot,a⟩ ⟨t.robot,a⟩ ∧
      Primitive T j [] ⟨t.robot,a⟩ t ∧
      (∀ x∈s.robot::l, a x=true) := by
  have hw : Walk T.edge s.robot l t.robot := trace_walk h
  let path := fun i => (s.robot::l).getD i t.robot
  let proj := project T.cuts (path 0) (path l.length)
  have sp : Spine T path l.length := simple_walk_spine hw nd hr
  have p0 : path 0=s.robot := rfl
  have pEnd : path l.length=t.robot := getD_end hw
  have hlift := lift_primitive (path:=path) (proj:=proj) h 0 p0.symm
    (indexed_spine s.robot l t.robot) (by intro k hlo hhi; exact spine_project sp (by simpa using hhi))
  have hlift' : P2775Reorder.Legal (P2775Reorder.Obstacle path T.edge)
    (P2775Reorder.Robot path proj T.edge) o l.length (asBoard 0 s) (asBoard l.length t) := by
    simpa using hlift
  rcases P2775Reorder.straight_segment path proj T.edge (projection_cut_of_spine sp) hlift' with
    ⟨i,j,u,v,hs,hf,hm,hp,hfree⟩
  rcases run_stationary (fun _ _ h=>future_obstacle h) hf with ⟨hu,hfu⟩
  rcases run_stationary (fun _ _ h=>past_obstacle h) hp with ⟨hv,hpv⟩
  have uindex : u.index=0 := hu.symm
  have vindex : v.index=l.length := hv
  have eqocc := (P2775Reorder.robot_block path proj T.edge hm).2.1
  let a := complement u.occ
  have hp' : Primitive T i [] s ⟨s.robot,a⟩ := by
    cases s
    simpa [asWorld,asBoard,complement_involutive,uindex,p0,a] using hfu
  have hq' : Primitive T j [] ⟨t.robot,a⟩ t := by
    cases t
    simpa [asWorld,asBoard,complement_involutive,vindex,pEnd,a,eqocc] using hpv
  have hstart := P2775BridgeTrace.end_free hp' free
  have ha : ∀ x∈s.robot::l, a x=true := by
    intro x hx
    rcases List.mem_cons.mp hx with hx|hx
    · simpa [hx] using hstart
    · rcases List.getElem_of_mem hx with ⟨k,hk,he⟩
      have hk' : 0<k+1 := by omega
      have hk'' : k+1≤l.length := by omega
      have hf := hfree (k+1) hk' hk''
      rw [uindex,Nat.zero_add] at hf
      have hx' : path (k+1)=x := by
        unfold path
        rw [List.getD_cons_succ]
        unfold List.getD; rw [List.getElem?_eq_getElem hk]; simp [he]
      rw [hx'] at hf
      simp [a,complement,hf]
  exact ⟨i,j,a,hs,hp',hw.run a ha,hq',ha⟩

#print axioms straight_primitive
end P2775Concrete
