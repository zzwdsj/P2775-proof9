import ForkWindow
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual
variable {T : RootedTree}

abbrev Rule := Nat → Nat → Prop
def Allows (R : Rule) (p : PairList Nat) := ∀ e ∈ p, R e.1 e.2

-- Each old supply y can be replaced by x, with a one-use credit f.
inductive Transfer (d : Nat → Nat → Nat) (old new : Rule) :
    List Nat → List Nat → Nat → Prop where
  | nil : Transfer d old new [] [] 0
  | cons {x y f X Y n} :
      (∀ v, old y v → new x v ∧ d x v ≤ f + d y v) →
      Transfer d old new X Y n → Transfer d old new (x::X) (y::Y) (f+n)

variable {d : Nat → Nat → Nat} {old new : Rule} {X Y : List Nat} {n : Nat}

theorem Transfer.apply_partial (tr : Transfer d old new X Y n)
    (nx : X.Nodup) (ny : Y.Nodup) (p : PairList Nat)
    (np : (src p).Nodup) (sub : ∀ y∈src p, y∈Y) (ok : Allows old p) :
    ∃ q, (src q).Nodup ∧ (∀ x∈src q, x∈X) ∧ (dst q).Perm (dst p) ∧
      Allows new q ∧ cost d q ≤ n + cost d p := by
  induction tr generalizing p with
  | nil =>
    cases p with
    | nil => exact ⟨[],by simp [src],sub,.refl _,by simp [Allows],by simp⟩
    | cons e p => exact False.elim (List.not_mem_nil (sub e.1 (by simp [src])))
  | @cons x y f X Y n rule tail ih =>
    obtain ⟨xx,nx⟩ := List.nodup_cons.mp nx
    obtain ⟨yy,ny⟩ := List.nodup_cons.mp ny
    by_cases hy : y ∈ src p
    · obtain ⟨v,r,perm⟩ := pull_src hy
      have sp : (src p).Perm (y::src r) := perm.map Prod.fst
      obtain ⟨abs,nr⟩ := List.nodup_cons.mp (sp.nodup_iff.mp np)
      obtain ⟨q,nq,sq,dq,oq,fee⟩ := ih nx ny r nr (by
        intro z hz
        exact (List.mem_cons.mp (sub z (sp.mem_iff.mpr (.tail _ hz)))).resolve_left
          (fun eq => abs (eq ▸ hz)))
        (fun e he => ok e (perm.mem_iff.mpr (.tail _ he)))
      obtain ⟨good,le⟩ := rule v (ok (y,v) (perm.mem_iff.mpr (.head _)))
      refine ⟨(x,v)::q,List.nodup_cons.mpr ⟨fun h => xx (sq x h),nq⟩,?_,
        (List.Perm.cons v dq).trans (perm.map Prod.snd).symm,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|h
        · exact .head _
        · exact .tail _ (sq z h)
      · intro e he
        rcases List.mem_cons.mp he with rfl|h
        · exact good
        · exact oq e h
      · rw [cost_perm d perm,cost,cost]; omega
    · obtain ⟨q,nq,sq,dq,oq,fee⟩ := ih nx ny p np (by
        intro z hz
        exact (List.mem_cons.mp (sub z hz)).resolve_left (fun eq => hy (eq ▸ hz))) ok
      exact ⟨q,nq,fun z hz => .tail _ (sq z hz),dq,oq,by omega⟩


def SupplyRule (task delayed : Nat → Prop) (u a : Nat) : Rule :=
  fun x v => task v ∧ (x=u ∨ x=a → delayed v)

variable {task delayed : Nat → Prop} {u a c : Nat}

theorem regular_transfer (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (p : PairList Nat) (nu : u ∉ src p) (na : a ∉ src p) :
    Transfer d (SupplyRule task delayed u c) (SupplyRule task delayed u a)
      (src p) (dst p) (cost d p) := by
  induction p with
  | nil => exact .nil
  | cons e p ih =>
    obtain ⟨x,y⟩ := e
    simp only [src,List.map_cons,List.mem_cons,not_or] at nu na
    exact .cons (fun v hv => ⟨⟨hv.1,fun h => False.elim
      (h.elim (Ne.symm nu.1) (Ne.symm na.1))⟩,tri x y v⟩) (ih nu.2 na.2)


theorem swap_at_child (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (same : ∀ v, task v → d a v = d c v)
    (p : PairList Nat) (nx : (src p).Nodup)
    (nu : u ∉ src p) (ha : a ∈ src p) (hc : c ∈ dst p) :
    ∃ X Y n, (src p).Perm X ∧ (dst p).Perm Y ∧ n ≤ cost d p ∧
      Transfer d (SupplyRule task delayed u c) (SupplyRule task delayed u a) X Y n := by
  obtain ⟨x,r,pr⟩ := pull_dst hc
  have sx : (src p).Perm (x::src r) := pr.map Prod.fst
  have sy : (dst p).Perm (c::dst r) := pr.map Prod.snd
  obtain ⟨abs,_⟩ := List.nodup_cons.mp (sx.nodup_iff.mp nx)
  have ux : x ≠ u := fun eq => nu (sx.mem_iff.mpr (by rw [eq]; exact .head _))
  have ur : u ∉ src r := fun h => nu (sx.mem_iff.mpr (.tail _ h))
  have ac : ∀ v, SupplyRule task delayed u c c v →
      SupplyRule task delayed u a a v ∧ d a v ≤ 0 + d c v := by
    intro v h
    exact ⟨⟨h.1,fun _ => h.2 (.inr rfl)⟩,by rw [same v h.1,Nat.zero_add]; exact Nat.le_refl _⟩
  rw [cost_perm d pr,cost]
  by_cases eq : x=a
  · subst x
    exact ⟨_,_,_,sx,sy,by omega,.cons ac (regular_transfer tri r ur abs)⟩
  have ar := (List.mem_cons.mp (sx.mem_iff.mp ha)).resolve_left (Ne.symm eq)
  obtain ⟨y,s,rs⟩ := pull_src ar
  have ss : (src r).Perm (a::src s) := rs.map Prod.fst
  have us : u ∉ src s := fun h => ur (ss.mem_iff.mpr (.tail _ h))
  have nas := (List.nodup_cons.mp (ss.nodup_iff.mp
    (List.nodup_cons.mp (sx.nodup_iff.mp nx)).2)).1
  have xy : ∀ v, SupplyRule task delayed u c y v →
      SupplyRule task delayed u a x v ∧ d x v ≤ (d x c + d a y) + d y v := by
    intro v h
    have h1 := tri x c v
    rw [← same v h.1] at h1
    have h2 := tri a y v
    exact ⟨⟨h.1,fun hh => False.elim (hh.elim ux eq)⟩,by omega⟩
  refine ⟨_,_,_,(sx.trans (.cons x ss)).trans (.swap _ _ _),
    sy.trans (.cons c (rs.map Prod.snd)),?_,.cons ac (.cons xy (regular_transfer tri s us nas))⟩
  rw [cost_perm d rs,cost]; omega



theorem fix_shared (diag : ∀ x, d x x=0) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (p : PairList Nat) (L : List Nat) :
    ∃ q, (src p).Perm (src q) ∧ (dst p).Perm (dst q) ∧ cost d q ≤ cost d p ∧
      ∀ z∈L, z∈src p → z∈dst p → (z,z)∈q := by
  induction L generalizing p with
  | nil => exact ⟨p,.refl _,.refl _,Nat.le_refl _,by simp⟩
  | cons x L ih =>
    by_cases h : x∈src p ∧ x∈dst p
    · obtain ⟨r,s,t,b⟩ := fix_common_remove d diag tri p x h.1 h.2
      obtain ⟨q,sq,tq,bq,f⟩ := ih r
      refine ⟨(x,x)::q,s.trans (.cons x sq),t.trans (.cons x tq),
        by rw [cost,diag,Nat.zero_add]; exact Nat.le_trans bq b,?_⟩
      intro z hz zs zt
      by_cases eq : z=x
      · exact eq.symm ▸ (show (x,x)∈(x,x)::q from .head _)
      exact .tail _ (f z ((List.mem_cons.mp hz).resolve_left eq)
        ((List.mem_cons.mp (s.mem_iff.mp zs)).resolve_left eq)
        ((List.mem_cons.mp (t.mem_iff.mp zt)).resolve_left eq))
    · obtain ⟨q,s,t,b,f⟩ := ih p
      refine ⟨q,s,t,b,?_⟩
      intro z hz zs zt
      rcases List.mem_cons.mp hz with rfl|hL
      · exact False.elim (h ⟨zs,zt⟩)
      exact f z hL zs zt



theorem pullback_supply (diag : ∀ x, d x x=0) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (same : ∀ v, task v → d a v = d c v) (au : a ≠ u) (cu : c ≠ u)
    (p : PairList Nat) (nx : (src p).Nodup) (ny : (dst p).Nodup)
    (hu : u∈src p) (fu : u∈dst p) (ha : a∈src p) (hc : c∈dst p)
    (b : PairList Nat) (nb : (src b).Nodup) (sub : ∀ y∈src b, y∈dst p)
    (ok : Allows (SupplyRule task delayed u c) b) :
    ∃ q, (src q).Nodup ∧ (∀ x∈src q, x∈src p) ∧ (dst q).Perm (dst b) ∧
      Allows (SupplyRule task delayed u a) q ∧ cost d q ≤ cost d p + cost d b := by
  obtain ⟨r,s,t,fee⟩ := fix_common_remove d diag tri p u hu fu
  obtain ⟨abs,nr⟩ := List.nodup_cons.mp (s.nodup_iff.mp nx)
  obtain ⟨X,Y,n,hx,hy,bound,tr⟩ := swap_at_child (delayed:=delayed) tri same r nr abs
    ((List.mem_cons.mp (s.mem_iff.mp ha)).resolve_left au)
    ((List.mem_cons.mp (t.mem_iff.mp hc)).resolve_left cu)
  have full : Transfer d (SupplyRule task delayed u c) (SupplyRule task delayed u a)
      (u::X) (u::Y) (0+n) := .cons (fun v h =>
        ⟨⟨h.1,fun _ => h.2 (.inl rfl)⟩,by simp⟩) tr
  have sx := s.trans (.cons u hx)
  have sy := t.trans (.cons u hy)
  obtain ⟨q,nq,sq,dq,oq,bq⟩ := full.apply_partial (sx.nodup_iff.mp nx)
    (sy.nodup_iff.mp ny) b nb (fun y h => sy.mem_iff.mp (sub y h)) ok
  exact ⟨q,nq,fun x h => sx.mem_iff.mpr (sq x h),dq,oq,by omega⟩

#print axioms Transfer.apply_partial
#print axioms fix_shared
#print axioms swap_at_child
#print axioms pullback_supply
end P2775Temporal
