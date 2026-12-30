import Std

namespace P2775Discrepancy
abbrev Holes := Nat → Bool

def shift (a : Holes) (u v : Nat) : Holes :=
  fun x => if x=u then false else if x=v then true else a x

def gap (x y : Nat) : Nat := x-y+(y-x)

theorem gap_triangle (a b c : Nat) : gap a c ≤ gap a b + gap b c := by
  simp only [gap]
  omega

theorem shift_comm (a : Holes) {u v x y : Nat}
    (ux : u ≠ x) (uy : u ≠ y) (vx : v ≠ x) (vy : v ≠ y) :
    shift (shift a u v) x y = shift (shift a x y) u v := by
  funext z
  by_cases h1 : z=u <;> by_cases h2 : z=v <;> by_cases h3 : z=x <;> by_cases h4 : z=y <;>
    simp_all [shift]

theorem skip_source (a : Holes) {i j y : Nat}
    (ij : i ≠ j) (iy : i ≠ y) (yj : y ≠ j) (hy : a y=false) :
    shift (shift a i y) y j = shift a i j := by
  funext z
  by_cases h1 : z=i <;> by_cases h2 : z=j <;> by_cases h3 : z=y <;>
    simp_all [shift]

theorem skip_target (a : Holes) {i j x : Nat}
    (ij : i ≠ j) (ix : i ≠ x) (xj : x ≠ j) (hx : a x=true) :
    shift (shift a x j) i x = shift a i j := by
  funext z
  by_cases h1 : z=i <;> by_cases h2 : z=j <;> by_cases h3 : z=x <;>
    simp_all [shift]

theorem substitute_source (a : Holes) {i j y : Nat}
    (ij : i ≠ j) (iy : i ≠ y) (yj : y ≠ j) (hj : a j=false) :
    shift (shift a i j) j y = shift a i y := by
  funext z
  by_cases h1 : z=i <;> by_cases h2 : z=j <;> by_cases h3 : z=y <;>
    simp_all [shift]

theorem substitute_target (a : Holes) {i j x : Nat}
    (ij : i ≠ j) (ix : i ≠ x) (xj : x ≠ j) (hi : a i=true) :
    shift (shift a i j) x i = shift a x j := by
  funext z
  by_cases h1 : z=i <;> by_cases h2 : z=j <;> by_cases h3 : z=x <;>
    simp_all [shift]

variable (inside : Nat → Prop) (dep : Nat → Nat) (dist : Nat → Nat → Nat)
variable (valid : Nat → Nat → Prop)

-- The old world has a hole at i, the new world has it at j instead.
def Relate (a b : Holes) (credit : Nat) : Prop :=
  a=b ∨ ∃ i j, inside i ∧ inside j ∧ i ≠ j ∧
    a i=true ∧ a j=false ∧ b=shift a i j ∧ gap (dep i) (dep j)≤credit

def LegalMove (a : Holes) (u v : Nat) : Prop :=
  u ≠ v ∧ valid u v ∧ a u=true ∧ a v=false

-- New world may either skip a movement or perform a substitute endpoint
-- exchange. We measure the length of the unique path as its cost.
def Action (a b : Holes) (cost : Nat) : Prop :=
  (a=b ∧ cost=0) ∨
    ∃ u v, LegalMove valid a u v ∧ b=shift a u v ∧ cost=dist u v

-- The metric of the region is attached to the rest by a single portal:
-- differences between depths bound motion within it; paths to any
-- outside point have the same outside length, and accessibility (with
-- the robot outside the region) does not depend on the inside endpoint.
structure RegionMetric : Prop where
  lipschitz : ∀ u v, inside u → inside v → gap (dep u) (dep v) ≤ dist u v
  outsideSource : ∀ i j y, inside i → inside j → ¬inside y →
    dist j y ≤ dist i y + gap (dep i) (dep j)
  outsideTarget : ∀ i j x, inside i → inside j → ¬inside x →
    dist x i ≤ dist x j + gap (dep i) (dep j)
  accessSource : ∀ i j y, inside i → inside j → ¬inside y →
    valid i y → valid j y
  accessTarget : ∀ i j x, inside i → inside j → ¬inside x →
    valid x j → valid x i

-- Simulate ONE old endpoint exchange without creating a negative balance
-- of saved cost. Update the discrepancy/credit or merge configurations.
theorem simulate_step (metric : RegionMetric inside dep dist valid)
    {a b : Holes} {credit u v : Nat}
    (h : Relate inside dep a b credit) (legal : LegalMove valid a u v) :
    ∃ b' cost credit', Action dist valid b b' cost ∧
      cost+credit'=dist u v+credit ∧
      Relate inside dep (shift a u v) b' credit' := by
  rcases legal with ⟨huv,hvalid,hu,hv⟩
  rcases h with h|⟨i,j,hiR,hjR,hij,hi,hj,rfl,hcred⟩
  · subst b
    exact ⟨shift a u v,dist u v,credit,
      .inr ⟨u,v,⟨huv,hvalid,hu,hv⟩,rfl,rfl⟩,rfl,.inl rfl⟩
  · by_cases hsource : u=i
    · subst u
      by_cases htarget : v=j
      · subst v
        exact ⟨shift a i j,0,dist i j+credit,.inl ⟨rfl,rfl⟩,by omega,.inl rfl⟩
      · by_cases hvR : inside v
        · have hmetric := metric.lipschitz i v hiR hvR
          have htri := gap_triangle (dep v) (dep i) (dep j)
          have hsym : gap (dep v) (dep i)=gap (dep i) (dep v) := by simp [gap]; omega
          rw [hsym] at htri
          refine ⟨shift a i j,0,dist i v+credit,.inl ⟨rfl,rfl⟩,by omega,.inr ?_⟩
          refine ⟨v,j,hvR,hjR,htarget,?_,?_,?_,by omega⟩
          · simp [shift,Ne.symm huv]
          · simp [shift,Ne.symm hij,Ne.symm htarget,hj]
          · exact (skip_source a hij huv htarget hv).symm
        · have hc := metric.outsideSource i j v hiR hjR hvR
          have ha := metric.accessSource i j v hiR hjR hvR hvalid
          have eq := substitute_source a hij huv htarget hj
          refine ⟨shift (shift a i j) j v,dist j v,dist i v+credit-dist j v,?_,by omega,.inl eq.symm⟩
          exact .inr ⟨j,v,⟨Ne.symm htarget,ha,by simp [shift,Ne.symm hij],by simp [shift,Ne.symm huv,htarget,hv]⟩,rfl,rfl⟩
    · by_cases htarget : v=j
      · subst v
        by_cases huR : inside u
        · have hmetric := metric.lipschitz u j huR hjR
          have htri := gap_triangle (dep i) (dep j) (dep u)
          have hsym : gap (dep j) (dep u)=gap (dep u) (dep j) := by simp [gap]; omega
          rw [hsym] at htri
          refine ⟨shift a i j,0,dist u j+credit,.inl ⟨rfl,rfl⟩,by omega,.inr ?_⟩
          refine ⟨i,u,hiR,huR,Ne.symm hsource,?_,?_,?_,by omega⟩
          · simp [shift,Ne.symm hsource,hij,hi]
          · simp [shift]
          · exact (skip_target a hij (Ne.symm hsource) huv hu).symm
        · have hc := metric.outsideTarget i j u hiR hjR huR
          have ha := metric.accessTarget i j u hiR hjR huR hvalid
          have eq := substitute_target a hij (Ne.symm hsource) huv hi
          refine ⟨shift (shift a i j) u i,dist u i,dist u j+credit-dist u i,?_,by omega,.inl eq.symm⟩
          exact .inr ⟨u,i,⟨hsource,ha,by simp [shift,hsource,huv,hu],by simp [shift]⟩,rfl,rfl⟩
      · -- Both endpoints are shared, so the two shifts commute.
        have uj : u ≠ j := by intro eq; rw [eq,hj] at hu; contradiction
        have vi : v ≠ i := by intro eq; rw [eq,hi] at hv; contradiction
        have commute := shift_comm a (u:=i) (v:=j)
            (x:=u) (y:=v) (Ne.symm hsource) (Ne.symm vi) (Ne.symm uj) (Ne.symm htarget)
        refine ⟨shift (shift a i j) u v,dist u v,credit,?_,rfl,.inr ?_⟩
        · exact .inr ⟨u,v,⟨huv,hvalid,by simp [shift,hsource,uj,hu],by simp [shift,vi,htarget,hv]⟩,rfl,rfl⟩
        · exact ⟨i,j,hiR,hjR,hij,by simp [shift,Ne.symm hsource,Ne.symm vi,hi],by simp [shift,Ne.symm uj,Ne.symm htarget,hj],commute,hcred⟩


theorem agree_outside {a b : Holes} {c x : Nat}
    (h : Relate inside dep a b c) (hx : ¬inside x) : a x = b x := by
  rcases h with h|⟨i,j,hi,hj,hij,h1,h2,rfl,hc⟩
  · rw [h]
  · have xi : x ≠ i := by intro eq; exact hx (eq ▸ hi)
    have xj : x ≠ j := by intro eq; exact hx (eq ▸ hj)
    simp [shift,xi,xj]

-- Non-obstacle vertices are "holes", including the robot's vertex.
-- A robot move therefore changes only the robot position. A hole
-- exchange is a macro operation, realized by a path of legal slides.
structure World where
  robot : Nat
  holes : Holes

variable (allowed : Nat → Nat → Nat → Prop)
variable (adj : Nat → Nat → Prop)

-- A suffix plan in which the robot always remains outside the discarded
-- region. allowed r u v means that the u-v exchange path avoids r.
inductive Suffix : Nat → World → World → Prop where
  | nil (w) : Suffix 0 w w
  | obstacle {r a u v o w} :
    ¬inside r →
    LegalMove (allowed r) a u v →
    Suffix o ⟨r,shift a u v⟩ w →
    Suffix (dist u v+o) ⟨r,a⟩ w
  | robot {r v a o w} :
    ¬inside r → ¬inside v → adj r v →
    a r=true → a v=true →
    Suffix o ⟨v,a⟩ w →
    Suffix (1+o) ⟨r,a⟩ w

-- The one-step simulation extends by induction to a full suffix whose
-- robot stays outside the region, preserving all remaining saved cost.
theorem simulate_suffix
    (metrics : ∀ r, ¬inside r → RegionMetric inside dep dist (allowed r))
    {o : Nat} {old new : World}
    (plan : Suffix inside dist allowed adj o old new) :
    ∀ {b : Holes} {credit : Nat}, Relate inside dep old.holes b credit →
      ∃ w cost credit',
        Suffix inside dist allowed adj cost ⟨old.robot,b⟩ w ∧
        cost+credit'=o+credit ∧ w.robot=new.robot ∧
        Relate inside dep new.holes w.holes credit' := by
  induction plan with
  | nil w =>
    intro b credit hr
    exact ⟨⟨w.robot,b⟩,0,credit,Suffix.nil _,by omega,rfl,hr⟩
  | @obstacle r a u v o w hout hlegal htail ih =>
    intro b credit hrel
    rcases simulate_step inside dep dist (allowed r) (metrics r hout) hrel hlegal with
      ⟨b',k,c',ha,hk,hrel'⟩
    rcases ih hrel' with ⟨w',cost,c'',hp,hc,hr,he⟩
    rcases ha with ⟨hb,hk0⟩ | ⟨x,y,hxy,hb,hkd⟩
    · subst b'
      subst k
      exact ⟨w',cost,c'',hp,by omega,hr,he⟩
    · subst b'
      subst k
      exact ⟨w',dist x y+cost,c'',Suffix.obstacle hout hxy hp,by omega,hr,he⟩
  | @robot r v a o w hout hvout hedge h1 h2 htail ih =>
    intro b credit hrel
    have h1' : b r=true := (agree_outside inside dep hrel hout).symm.trans h1
    have h2' : b v=true := (agree_outside inside dep hrel hvout).symm.trans h2
    rcases ih hrel with ⟨w',cost,c',hp,hc,hr,he⟩
    exact ⟨w',1+cost,c',Suffix.robot hout hvout hedge h1' h2' hp,by omega,hr,he⟩

-- If the old and new holes differ just by equal-depth endpoints in
-- the discarded region, the entire suffix can be replayed no dearer.
theorem equal_depth_suffix
    (metrics : ∀ r, ¬inside r → RegionMetric inside dep dist (allowed r))
    {o : Nat} {old new : World} {i j : Nat}
    (plan : Suffix inside dist allowed adj o old new)
    (hi : inside i) (hj : inside j) (hij : i≠j)
    (h1 : old.holes i=true) (h2 : old.holes j=false)
    (hd : dep i=dep j) :
    ∃ w cost,
      Suffix inside dist allowed adj cost ⟨old.robot,shift old.holes i j⟩ w ∧
      cost≤o ∧ w.robot=new.robot := by
  have hr : Relate inside dep old.holes (shift old.holes i j) 0 :=
    .inr ⟨i,j,hi,hj,hij,h1,h2,rfl,by simp [gap,hd]⟩
  rcases simulate_suffix inside dep dist allowed adj metrics plan hr with
     ⟨w,cost,credit,hp,hc,hrobot,he⟩
  exact ⟨w,cost,hp,by omega,hrobot⟩

#print axioms simulate_step
#print axioms equal_depth_suffix
end P2775Discrepancy
