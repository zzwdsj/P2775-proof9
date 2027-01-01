import AFProbe
namespace AFStation
open P2775Temporal.Scan
open P2775Temporal.AFBridge

def x0 (a z:Int) := min a (1+z)
def r0 (a b h z:Int) := b+1+z-x0 a z-h
def a0 (a l z:Int) := a-x0 a z+z*l
def lock (l z y:Int) := (1-z)*l+y
def k0 (a l z y:Int) := a0 a l z+lock l z y
def switch (a z:Int) : Prop := z=1 ∧ 2≤a
instance (a z:Int) : Decidable (switch a z) := inferInstanceAs (Decidable (_ ∧ _))
def delta (a z:Int) : Int := if switch a z then 1 else 0
def rb (a b h z:Int) := r0 a b h z+delta a z
def kb (a l z y:Int) := k0 a l z y+delta a z
def xb (a z:Int) := x0 a z-delta a z
def greedyI (a b h z m:Int) := min a (1+z-(if z=1 ∧ m>0 ∧ b<h+m then 1 else 0))
def costI (c pre z y x m:Int) := c+pre+3*z+(if y=2 then 1 else 0)-(if z=1 ∧ 0<m ∧ x<2 then 2 else 0)

theorem r0_bound (a b h z:Int) (ha:0≤a) (hb:0≤b) (hh:0≤h∧h≤1) (hz:z=0∨z=1) :
    -1≤r0 a b h z := by
  unfold r0 x0
  have hm:=Int.min_le_right a (1+z)
  omega

theorem partition (a b h z m:Int) (ha:0≤a) (hb:0≤b) (hh:0≤h∧h≤1)
    (hz:z=0∨z=1) (hm:1≤m) :
    (m≤r0 a b h z) ∨
    (switch a z ∧ m=rb a b h z ∧ 1≤rb a b h z) ∨
    (m=rb a b h z+1 ∧ 0≤rb a b h z) ∨
    rb a b h z+2≤m := by
  unfold rb delta
  by_cases hs:switch a z
  · simp only [hs,if_true,true_and]
    omega
  · simp only [hs,if_false,false_and,Int.add_zero,false_or]
    omega

theorem debt_spend (a b h z m:Int) (ha:0≤a) (hh:0≤h∧h≤1) (hz:z=0∨z=1)
    (hm:1≤m) (hmr:m≤r0 a b h z) :
    greedyI a b h z m=x0 a z := by
  rcases hz with hz|hz
  · simp [greedyI,x0,hz]
  · subst z
    by_cases ha':2≤a
    · have hx:x0 a 1=2 := by unfold x0; omega
      unfold r0 at hmr
      rw [hx] at hmr
      have hf:¬b<h+m := by omega
      simp [greedyI,hx,hf,show min a 2=2 by omega]
    · have hax:a≤1 := by omega
      unfold greedyI x0
      simp only [Int.reduceAdd,true_and]
      split <;> omega

theorem after_debt_spend (a b h z m:Int) (ha:0≤a) (hz:z=0∨z=1)
    (hm:1≤m) (hmr:r0 a b h z<m) :
    greedyI a b h z m=xb a z := by
  rcases hz with hz|hz
  · subst z; simp [greedyI,xb,delta,switch,x0]
  · subst z
    by_cases ha':2≤a
    · have hx:x0 a 1=2 := by unfold x0; omega
      unfold r0 at hmr
      rw [hx] at hmr
      have hf:b<h+m := by omega
      simp [greedyI,xb,delta,switch,hx,hf,ha',show 0<m by omega,show min a 1=1 by omega]
    · have ha1:a≤1 := by omega
      unfold greedyI xb delta switch x0
      simp only [true_and,Int.reduceAdd,ha',if_false,Int.sub_zero]
      split <;> omega

theorem greedy_bridge (r:Layer) (v:State) (p:Pick) :
    greedy r v p=greedyI v.a v.b r.realHole.toNat p.stop p.m := by
  simp only [greedy,greedyI]
  by_cases hz:p.stop=1
  · by_cases hm:0<p.m
    · have he:(p.stop:Int)=1 := by omega
      have hm':0<(p.m:Int) := by omega
      simp [hz,hm,he,hm']
    · have hm':¬0<(p.m:Int) := by omega
      simp [hz,hm,hm']
  · have he:¬(p.stop:Int)=1 := by omega
    simp [hz,he]

theorem lock_bridge (r:Layer) (v:State) (p:Pick) (h:p.stop≤1) (x:Int) :
    (out r v p x).l = lock v.l p.stop p.y := by
  have hz:p.stop=0∨p.stop=1:=by omega
  rcases hz with he|he <;> simp [P2775Temporal.AFBridge.out,lock,he,Int.add_comm]

theorem unlock_bridge (r:Layer) (v:State) (p:Pick) (h:p.stop≤1) (x:Int) :
    (out r v p x).a = v.a-x+(p.stop:Int)*v.l+max 0 (balance r v p x) := by
  have hz:p.stop=0∨p.stop=1:=by omega
  rcases hz with he|he <;> simp [P2775Temporal.AFBridge.out,he]

theorem fee_bridge (r:Layer) (v:State) (p:Pick) (x c:Int) :
    LegalAF r v p x →
    c+(fee r p x:Int)=costI c (r.side.take p.m).sum p.stop p.y x p.m := by
  intro h
  unfold fee costI
  by_cases hz:p.stop=1
  · by_cases hm:0<p.m
    · by_cases hx:x<2
      · have he:(p.stop:Int)=1:=by omega
        have hp:0<(p.m:Int):=by omega
        simp [hz,hm,hx,he,hp]
        split <;> omega
      · have he:(p.stop:Int)=1:=by omega
        have hp:0<(p.m:Int):=by omega
        simp [hz,hm,hx,he,hp]
        split <;> omega
    · have hp:¬0<(p.m:Int):=by omega
      simp [hz,hm,hp]
      split <;> omega
  · have he:¬(p.stop:Int)=1:=by omega
    simp [hz,he]
    split <;> omega


theorem delta_nonneg (a z:Int) : 0≤delta a z := by unfold delta; split <;> omega
theorem rb_ge_r0 (a b h z:Int) : r0 a b h z≤rb a b h z := by
  have hh:=delta_nonneg a z
  unfold rb;omega

theorem state_ext (u v:State) (ha:u.a=v.a) (hl:u.l=v.l) (hb:u.b=v.b) : u=v := by
  cases u; cases v; simp_all

def debtOut (a l b h z y m:Int) : State :=
  ⟨a0 a l z,lock l z y,r0 a b h z-m⟩
def surplusOut (a l b h z y m:Int) : State :=
  ⟨kb a l z y + m-rb a b h z-lock l z y,lock l z y,0⟩
def debtFee (a l b h z y m c pre:Int) :=
  costI c pre z y (x0 a z) m + k0 a l z y+r0 a b h z-m
def surplusFee (a l b h z y m c pre:Int) :=
  costI c pre z y (xb a z) m + kb a l z y+m-rb a b h z

theorem debt_out_bridge (r:Layer) (v:State) (p:Pick) (c:Int)
    (g:LegalAF r v p (greedy r v p)) (hm:0<p.m)
    (hr:(p.m:Int)≤r0 v.a v.b r.realHole.toNat p.stop) :
    let w:=P2775Temporal.AFBridge.out r v p (greedy r v p)
    w = debtOut v.a v.l v.b r.realHole.toNat p.stop p.y p.m ∧
    c+(fee r p (greedy r v p):Int)+P2775Temporal.AFBridge.cut w =
      debtFee v.a v.l v.b r.realHole.toNat p.stop p.y p.m c (r.side.take p.m).sum := by
  have hv:=g.valid
  obtain ⟨ha,hl,hb⟩:=hv
  have hbit:=g.bit
  have hhz:(p.stop:Int)=0∨(p.stop:Int)=1:=by omega
  have hhole:0≤(r.realHole.toNat:Int)∧(r.realHole.toNat:Int)≤1:=by cases r.realHole <;> simp
  have hx:=debt_spend v.a v.b r.realHole.toNat p.stop p.m ha hhole hhz (by omega) hr
  have hg:greedy r v p=x0 v.a p.stop := (greedy_bridge r v p).trans hx
  have he:=unlock_bridge r v p hbit (greedy r v p)
  have hh:=lock_bridge r v p hbit (greedy r v p)
  have hf:=fee_bridge r v p (greedy r v p) c g
  let w:=P2775Temporal.AFBridge.out r v p (greedy r v p)
  change w.a = _ at he
  change w.l = _ at hh
  have hbal:balance r v p (greedy r v p) = -(r0 v.a v.b r.realHole.toNat p.stop-(p.m:Int)):=by
    rw [hg]; unfold balance r0; omega
  have ho:w=debtOut v.a v.l v.b r.realHole.toNat p.stop p.y p.m := by
    apply state_ext
    · rw [he,hbal,hg,show max 0 (-(r0 v.a v.b r.realHole.toNat p.stop-(p.m:Int)))=0 by omega]
      simp [debtOut,a0]
    · exact hh
    · change max 0 (-(balance r v p (greedy r v p)))=_
      rw [hbal]
      simp [debtOut]
      omega
  refine ⟨ho,?_⟩
  change c+(fee r p (greedy r v p):Int)+P2775Temporal.AFBridge.cut w = _
  rw [ho]
  unfold P2775Temporal.AFBridge.cut debtOut debtFee k0
  rw [hg] at hf ⊢
  simp only
  omega

theorem surplus_out_bridge (r:Layer) (v:State) (p:Pick) (c:Int)
    (g:LegalAF r v p (greedy r v p)) (hm:0<p.m)
    (hr:rb v.a v.b r.realHole.toNat p.stop+2≤(p.m:Int)) :
    let w:=P2775Temporal.AFBridge.out r v p (greedy r v p)
    w = surplusOut v.a v.l v.b r.realHole.toNat p.stop p.y p.m ∧
    c+(fee r p (greedy r v p):Int)+P2775Temporal.AFBridge.cut w =
      surplusFee v.a v.l v.b r.realHole.toNat p.stop p.y p.m c (r.side.take p.m).sum := by
  obtain ⟨ha,hl,hb⟩:=g.valid
  have hbit:=g.bit
  have hhz:(p.stop:Int)=0∨(p.stop:Int)=1:=by omega
  have hr0:=rb_ge_r0 v.a v.b r.realHole.toNat p.stop
  have hx:=after_debt_spend v.a v.b r.realHole.toNat p.stop p.m ha hhz (by omega) (by omega)
  have hg:greedy r v p=xb v.a p.stop := (greedy_bridge r v p).trans hx
  have he:=unlock_bridge r v p hbit (greedy r v p)
  have hh:=lock_bridge r v p hbit (greedy r v p)
  have hf:=fee_bridge r v p (greedy r v p) c g
  let w:=P2775Temporal.AFBridge.out r v p (greedy r v p)
  change w.a = _ at he
  change w.l = _ at hh
  have hbal:balance r v p (greedy r v p) = (p.m:Int)-rb v.a v.b r.realHole.toNat p.stop := by
    rw [hg]; unfold balance rb r0 xb; omega
  have ho:w=surplusOut v.a v.l v.b r.realHole.toNat p.stop p.y p.m := by
    apply state_ext
    · rw [he,hbal,hg,show max 0 ((p.m:Int)-rb v.a v.b r.realHole.toNat p.stop)=(p.m:Int)-rb v.a v.b r.realHole.toNat p.stop by omega]
      simp [surplusOut,kb,k0,a0,xb]
      omega
    · exact hh
    · change max 0 (-(balance r v p (greedy r v p)))=_
      rw [hbal]
      simp [surplusOut]
      omega
  refine ⟨ho,?_⟩
  change c+(fee r p (greedy r v p):Int)+P2775Temporal.AFBridge.cut w = _
  rw [ho]
  unfold P2775Temporal.AFBridge.cut surplusOut surplusFee
  rw [hg] at hf ⊢
  simp only
  omega

def category (a l:Int) := if a≤1 then a else if l≤2 then 2+l else 5
theorem category_large (a l:Int) (ha:2≤a) :
    category a l=min 5 (2+l) := by
  unfold category
  simp only [show ¬a≤1 by omega,if_false]
  split <;> omega

-- In debt mode x is a negative output coordinate, not the greedy spend.
theorem debt_curve (a l b h z y m c pre:Int) (hm:0<m) :
    let K:=k0 a l z y
    let R:=r0 a b h z
    let A:=a0 a l z
    let x:=m-R
    let base:=costI c 0 z y (x0 a z) 1
    m=x-(-R) ∧
    debtOut a l b h z y m = ⟨A,K-A,-x⟩ ∧
    debtFee a l b h z y m c pre=base+pre+K-x := by
  dsimp only
  unfold debtOut debtFee costI k0
  have hd:(z=1 ∧ 0<m ∧ x0 a z<2)↔(z=1 ∧ 0<(1:Int) ∧ x0 a z<2):=by simp [hm]
  simp only [hm,Int.zero_lt_one,true_and]
  constructor
  · omega
  constructor
  · apply state_ext <;> simp <;> omega
  · omega

theorem surplus_curve (a l b h z y m c pre:Int) (hl:0≤l) (hy:0≤y) (ha:0≤a)
    (hz:z=0∨z=1) (hh:0≤h∧h≤1) (hb:0≤b)
    (hm:rb a b h z+2≤m) :
    let K:=kb a l z y
    let R:=rb a b h z
    let L:=lock l z y
    let x:=K+m-R
    let base:=costI c 0 z y (xb a z) 1
    0<m ∧ 2≤x-L ∧ m=x-(K-R) ∧
    surplusOut a l b h z y m=⟨x-L,L,0⟩ ∧
    category (x-L) L=min 5 (2+L) ∧
    surplusFee a l b h z y m c pre=base+pre+x := by
  have hr:=r0_bound a b h z ha hb hh hz
  have hdelta:=delta_nonneg a z
  have hrb:=rb_ge_r0 a b h z
  have hmp:0<m := by omega
  have hbase:0≤a0 a l z := by
    unfold a0 x0
    rcases hz with hh|hh
    · simp [hh]; omega
    · simp [hh]; omega
  have hL:0≤lock l z y := by
    rcases hz with hz|hz <;> simp [lock,hz] <;> omega
  have hA:2≤kb a l z y+m-rb a b h z-lock l z y := by
    unfold kb k0;omega
  dsimp only
  refine ⟨hmp,hA,by omega,rfl,category_large _ _ hA,?_⟩
  unfold surplusFee costI
  have hd:(z=1 ∧ 0<m ∧ xb a z<2)↔(z=1 ∧ 0<(1:Int) ∧ xb a z<2):=by simp [hmp]
  simp only [hmp,Int.zero_lt_one,true_and]
  omega

-- Completeness of the C++ loop partition for every actual greedy pick.
theorem station_partition_bridge (r:Layer) (v:State) (p:Pick)
    (g:LegalAF r v p (greedy r v p)) :
    p.m=0 ∨
    (p.m:Int)≤r0 v.a v.b r.realHole.toNat p.stop ∨
    (switch v.a p.stop ∧ (p.m:Int)=rb v.a v.b r.realHole.toNat p.stop ∧
      1≤rb v.a v.b r.realHole.toNat p.stop) ∨
    ((p.m:Int)=rb v.a v.b r.realHole.toNat p.stop+1 ∧
      0≤rb v.a v.b r.realHole.toNat p.stop) ∨
    rb v.a v.b r.realHole.toNat p.stop+2≤(p.m:Int) := by
  by_cases hm:p.m=0
  · exact Or.inl hm
  · right
    obtain ⟨ha,hl,hb⟩:=g.valid
    have hbit:=g.bit
    have hz:(p.stop:Int)=0∨(p.stop:Int)=1:=by omega
    have hh:0≤(r.realHole.toNat:Int)∧(r.realHole.toNat:Int)≤1:=by cases r.realHole <;> simp
    exact partition v.a v.b r.realHole.toNat p.stop p.m ha hb hh hz (by omega)

end AFStation

#print axioms AFStation.r0_bound
#print axioms AFStation.partition
#print axioms AFStation.debt_spend
#print axioms AFStation.after_debt_spend
#print axioms AFStation.greedy_bridge
#print axioms AFStation.lock_bridge
#print axioms AFStation.unlock_bridge
#print axioms AFStation.fee_bridge
#print axioms AFStation.delta_nonneg
#print axioms AFStation.rb_ge_r0
#print axioms AFStation.state_ext
#print axioms AFStation.debt_out_bridge
#print axioms AFStation.surplus_out_bridge
#print axioms AFStation.category_large
#print axioms AFStation.debt_curve
#print axioms AFStation.surplus_curve
#print axioms AFStation.station_partition_bridge

