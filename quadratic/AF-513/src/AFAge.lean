import AFShortWindow
namespace AFAge
open P2775Temporal.Scan
open P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)
open AFShort (stock supply demand weight localWeight)
abbrev out := P2775Temporal.AFBridge.out
abbrev cut := P2775Temporal.AFBridge.cut

structure Age where
  a:Int
  l:Int
def ageTotal (q:Age):Int:=q.a+q.l
def initial (t:State):Age:=⟨t.a,t.l⟩
def ageValid (q:Age) (t:State):Prop:=0≤q.a∧0≤q.l∧q.a≤t.a∧q.l≤t.l
def ageStep (r:Raw) (q:Age):Age:=
  ⟨q.a-min q.a r.x+(if r.p.stop=1 then q.l else 0),
   if r.p.stop=1 then 0 else q.l⟩
def ageFold : List Raw→Age→Age
  | [],q=>q
  | r::rs,q=>ageFold rs (ageStep r q)

theorem initial_valid (t:State) (h:Valid t):ageValid (initial t) t := by
  exact ⟨h.1,h.2.1,by simp [initial],by simp [initial]⟩

theorem age_step_valid (r:Raw) (q:Age) (t:State) (g:LegalAF r.r t r.p r.x)
    (h:ageValid q t):
    ageValid (ageStep r q) (out r.r t r.p r.x) := by
  obtain ⟨ha,hl,haw,hlw⟩:=h
  have hx:=g.available
  have hx0:=g.nonneg
  have hy:=g.release
  unfold ageValid ageStep out P2775Temporal.AFBridge.out
  by_cases hs:r.p.stop=1
  · simp [hs];omega
  · simp [hs];omega

theorem age_step_total (r:Raw) (q:Age):
    ageTotal (ageStep r q)=ageTotal q-min q.a r.x := by
  unfold ageTotal ageStep
  split <;> simp_all <;> omega

theorem age_birth_bound (r:Raw) (q:Age) (t:State) (g:LegalAF r.r t r.p r.x)
    (h:ageValid q t):
    stock (out r.r t r.p r.x)-ageTotal (ageStep r q)≤
      stock t-ageTotal q+3*(localWeight r.r:Int) := by
  have hstock:=AFShort.step_stock r.r t r.p r.x g
  have hage:=age_step_total r q
  have hbound:=g.capacity
  have hbit:=g.bit
  have hx:=g.use
  have hx0:=g.nonneg
  have hy:=g.release
  have hb:=g.valid.2.2
  have hh:0≤(r.r.realHole.toNat:Int)∧(r.r.realHole.toNat:Int)≤1:=by cases r.r.realHole <;> simp
  unfold balance at hstock
  have hmin:=Int.min_le_right q.a r.x
  have hmax:max 0 ((r.r.realHole.toNat:Int)+r.p.m-1-r.p.stop+r.x-t.b)≤(r.r.realHole.toNat:Int)+r.p.m:=by omega
  have hA:=h.1
  change stock (out r.r t r.p r.x)=_ at hstock
  unfold localWeight
  omega

theorem age_fold_valid {t u:State} {rs:List Raw} {c:Int} (h:RawTrace t rs u c) (q:Age)
    (hq:ageValid q t):ageValid (ageFold rs q) u := by
  induction h generalizing q with
  | nil=>exact hq
  | @cons t r rs u n g ht ih=>exact ih _ (age_step_valid r q t g hq)

theorem age_fold_birth_bound {t u:State} {rs:List Raw} {c:Int} (h:RawTrace t rs u c)
    (q:Age) (hq:ageValid q t):
    stock u-ageTotal (ageFold rs q)≤stock t-ageTotal q+3*(weight rs:Int) := by
  induction h generalizing q with
  | nil=>simp [ageFold,weight]
  | @cons t r rs u n g ht ih=>
    have h1:=age_birth_bound r q t g hq
    have h2:=ih (ageStep r q) (age_step_valid r q t g hq)
    change stock (AFSelection.Actual.out r.r t r.p r.x)-ageTotal (ageStep r q)≤_ at h1
    simp only [ageFold,weight,Int.natCast_add]
    omega

def present (q:Age) (locked:Bool):Prop:=if locked then 0<q.l else 0<q.a
def reduce (t:State) (locked:Bool):State:=
  if locked then {t with l:=t.l-1} else {t with a:=t.a-1}

theorem reduce_valid (q:Age) (t:State) (locked:Bool)
    (ha:ageValid q t) (hv:Valid t) (hp:present q locked):
    Valid (reduce t locked) := by
  obtain ⟨ha,hl,haw,hlw⟩:=ha
  obtain ⟨h1,h2,h3⟩:=hv
  cases locked <;> simp [reduce,present,Valid] at hp ⊢ <;> omega

theorem cut_reduced (t:State) (k:Bool):cut (reduce t k)=cut t-1 := by
  cases k <;> simp [reduce,cut,P2775Temporal.AFBridge.cut] <;> omega

theorem reduce_copy_legal (r:Raw) (q:Age) (t:State) (g:LegalAF r.r t r.p r.x)
    (h:ageValid q t) (k:Bool) (hp:present q k) (hx:k=false→r.x<q.a):
    LegalAF r.r (reduce t k) r.p r.x := by
  refine ⟨reduce_valid q t k h g.valid hp,g.give,g.capacity,g.parking,g.bit,g.last,g.nonneg,?_,g.use,g.release⟩
  cases k
  · have hxx:=hx rfl
    have haw:=h.2.2.1
    simp [reduce];omega
  · exact g.available

theorem old_removal_step (r:Raw) (q:Age) (t:State) (g:LegalAF r.r t r.p r.x)
    (h:ageValid q t) (desired:Bool) (hp:present (ageStep r q) desired):
    ∃ k,present q k ∧ LegalAF r.r (reduce t k) r.p r.x ∧
      out r.r (reduce t k) r.p r.x=reduce (out r.r t r.p r.x) desired := by
  have hX:=g.nonneg
  cases desired with
  | true=>
    have hz:r.p.stop≠1:=by intro h; simp [ageStep,present,h] at hp
    have hl:present q true:=by simpa [present,ageStep,hz] using hp
    refine ⟨true,hl,reduce_copy_legal r q t g h true hl (by simp),?_⟩
    apply AFStation.state_ext <;> simp [out,P2775Temporal.AFBridge.out,reduce,balance,hz] <;> omega
  | false=>
    by_cases hx:r.x<q.a
    · have ha:present q false:=by simp [present];omega
      refine ⟨false,ha,reduce_copy_legal r q t g h false ha (by simp [hx]),?_⟩
      apply AFStation.state_ext <;> simp [out,P2775Temporal.AFBridge.out,reduce,balance] <;> omega
    · have he:q.a-min q.a r.x=0:=by omega
      have hh:0<(if r.p.stop=1 then q.l else 0):=by simp [present,ageStep,he] at hp;exact hp
      have hz:r.p.stop=1:=by split at hh <;> omega
      have hl:present q true:=by simp [hz,present] at hh ⊢;exact hh
      refine ⟨true,hl,reduce_copy_legal r q t g h true hl (by simp),?_⟩
      apply AFStation.state_ext <;> simp [out,P2775Temporal.AFBridge.out,reduce,balance,hz] <;> omega

-- Given an old inherited token surviving to an endpoint, erase that
-- exact old token through the entire actual trace. The entry type of
-- the erased token (a or l) is constructed, not assumed. All original
-- picks and costs except the one crossing charge per layer are retained.
theorem old_removal_trace {t u:State} {rs:List Raw} {c:Int}
    (h:RawTrace t rs u c) (q:Age) (hq:ageValid q t)
    (desired:Bool) (hp:present (ageFold rs q) desired):
    ∃ k,present q k∧RawTrace (reduce t k) rs (reduce u desired) (c-rs.length) := by
  induction h generalizing q with
  | nil t=>exact ⟨desired,hp,by simp;exact .nil _⟩
  | @cons t r rs u n g h ih=>
    have hq':ageValid (ageStep r q) (out r.r t r.p r.x):=age_step_valid r q t g hq
    obtain ⟨k,hk,ht⟩:=ih (ageStep r q) hq' hp
    obtain ⟨j,hj,g',he⟩:=old_removal_step r q t g hq k hk
    change RawTrace (reduce (out r.r t r.p r.x) k) rs (reduce u desired) _ at ht
    rw [←he] at ht
    have hr:=RawTrace.cons g' ht
    have hcut:=cut_reduced (out r.r t r.p r.x) k
    rw [←he] at hcut
    refine ⟨j,hj,?_⟩
    have hcost:(fee r.r r.p r.x:Int)+AFSelection.Actual.cut
       (AFSelection.Actual.out r.r (reduce t j) r.p r.x)+(n-rs.length)=
      (fee r.r r.p r.x:Int)+AFSelection.Actual.cut (AFSelection.Actual.out r.r t r.p r.x)+n-(r::rs).length:=by
      change (fee r.r r.p r.x:Int)+cut (out r.r (reduce t j) r.p r.x)+(n-rs.length)=
        (fee r.r r.p r.x:Int)+cut (out r.r t r.p r.x)+n-(r::rs).length
      simp only [List.length_cons,Int.natCast_succ]
      omega
    rw [←hcost]
    exact hr

theorem older_inventory_exists {t u:State} {rs:List Raw} {c:Int}
    (h:RawTrace t rs u c) (hv:Valid t)
    (large:3*(weight rs:Int)<stock u):
    ∃ k, present (ageFold rs (initial t)) k := by
  have hh:=age_fold_birth_bound h (initial t) (initial_valid t hv)
  have hq:=age_fold_valid h (initial t) (initial_valid t hv)
  have h0:stock t=ageTotal (initial t):=rfl
  have ht:0<ageTotal (ageFold rs (initial t)):=by omega
  unfold ageTotal at ht
  by_cases hl:0<(ageFold rs (initial t)).l
  · exact ⟨true,hl⟩
  · exact ⟨false,by unfold present; simp;omega⟩

theorem erase_older_inventory {t u:State} {rs:List Raw} {c:Int}
    (h:RawTrace t rs u c) (hv:Valid t) (large:3*(weight rs:Int)<stock u):
    ∃ k l,present (initial t) k∧present (ageFold rs (initial t)) l∧
      RawTrace (reduce t k) rs (reduce u l) (c-rs.length) := by
  obtain ⟨l,hl⟩:=older_inventory_exists h hv large
  obtain ⟨k,hk,hr⟩:=old_removal_trace h (initial t) (initial_valid t hv) l hl
  exact ⟨k,l,hk,hl,hr⟩


def lessRelease (p:Pick):Pick:={p with y:=p.y-1}
def moreRelease (p:Pick):Pick:={p with y:=p.y+1}

theorem release_minus {r:Layer} {t:State} {p:Pick} {x:Int}
    (g:LegalAF r t p x) (hy:0<p.y):
    LegalAF r t (lessRelease p) x ∧
      out r t (lessRelease p) x=reduce (out r t p x) true ∧
      fee r (lessRelease p) x≤fee r p x := by
  have gy:=g.release
  have gend:=g.last
  refine ⟨⟨g.valid,g.give,g.capacity,g.parking,g.bit,?_,g.nonneg,g.available,g.use,?_⟩,?_,?_⟩
  · intro h
    obtain ⟨_,h0⟩:=gend h
    omega
  · simp [lessRelease];omega
  · apply AFStation.state_ext
    · rfl
    · simp [out,P2775Temporal.AFBridge.out,reduce,lessRelease]
      omega
    · rfl
  · let c:Nat:=(r.side.take p.m).sum+3*p.stop
    let d:Nat:=if p.stop=1∧p.m>0∧x<1+(p.stop:Int) then 2 else 0
    change c+(if p.y-1=2 then 1 else 0)-d≤c+(if p.y=2 then 1 else 0)-d
    have hbit:=g.bit
    have hy2:p.y≤2:=by omega
    by_cases h:p.y=2 <;> simp [h,show p.y-1≠2 by omega] <;> omega

theorem release_plus {r:Layer} {t:State} {p:Pick} {x:Int}
    (g:LegalAF r t p x) (hy:p.y<1+p.stop) (hend:r.terminal=false):
    LegalAF r t (moreRelease p) x ∧
      reduce (out r t (moreRelease p) x) true=out r t p x ∧
      (fee r (moreRelease p) x:Int)≤(fee r p x:Int)+1 := by
  refine ⟨⟨g.valid,g.give,g.capacity,g.parking,g.bit,?_,g.nonneg,g.available,g.use,?_⟩,?_,?_⟩
  · intro h;rw [hend] at h;contradiction
  · simp [moreRelease];omega
  · apply AFStation.state_ext
    · rfl
    · simp [out,P2775Temporal.AFBridge.out,reduce,moreRelease];omega
    · rfl
  · let c:Nat:=(r.side.take p.m).sum+3*p.stop
    let d:Nat:=if p.stop=1∧p.m>0∧x<1+(p.stop:Int) then 2 else 0
    change ((c+(if p.y+1=2 then 1 else 0)-d:Nat):Int)≤
      ((c+(if p.y=2 then 1 else 0)-d:Nat):Int)+1
    split <;> split <;> omega

theorem take_sum_le (xs:List Nat) (m n:Nat) (h:m≤n):
    (xs.take m).sum≤(xs.take n).sum := by
  induction xs generalizing m n with
  | nil=>simp
  | cons x xs ih=>
    cases m with
    | zero=>simp
    | succ m=>
      cases n with
      | zero=>omega
      | succ n=>
        have he:=ih m n (by omega)
        simp only [List.take_succ_cons,List.sum_cons]
        omega

-- An immediate surplus comes from an unused initial supplier. Delete
-- one without invalidating any direct-discount payment: delete the
-- center, if present; otherwise a side supplier, with a protected one
-- remaining whenever the old parking discount was present.
theorem surplus_birth_remove {r:Layer} {t:State} {p:Pick} {x:Int}
    (g:LegalAF r t p x) (hs:0<balance r t p x):
    ∃ keep m,
      AFVirtual.removed r p keep m=1 ∧
      LegalAF (AFVirtual.editLayer r keep) t (AFVirtual.editPick p m) x ∧
      out (AFVirtual.editLayer r keep) t (AFVirtual.editPick p m) x=
        reduce (out r t p x) false ∧
      fee (AFVirtual.editLayer r keep) (AFVirtual.editPick p m) x≤fee r p x := by
  have hr:AFVirtual.Rel t t 0:=⟨g.valid,g.valid,by omega,rfl,by omega,by omega⟩
  have hx:=g.use
  have hb:=g.valid.2.2
  have hbit:=g.bit
  by_cases hc:r.realHole=true
  · let kr:=false
    let m:=p.m
    have hd:AFVirtual.removed r p kr m=1:=by simp [AFVirtual.removed,AFVirtual.count,AFVirtual.editLayer,AFVirtual.editPick,hc,kr,m]
    have gn:=AFVirtual.edit_legal r p kr m t t 0 x hr (by simp [m]) g
    have hbal:=AFVirtual.balance_shift r p kr m t t 0 x hr
    rw [hd] at hbal
    have hfee:=AFVirtual.fee_removed_side r p kr m t t 0 x 0 hr (by simp [m]) g (by intro h;exact h.2.1)
    refine ⟨kr,m,hd,gn,?_,by change (fee r p x:Int)-(fee (AFVirtual.editLayer r kr) (AFVirtual.editPick p m) x:Int)=(r.side.take p.m).sum-(r.side.take p.m).sum at hfee;omega⟩
    apply AFStation.state_ext
    · change t.a-x+(if p.stop=1 then t.l else 0)+max 0 (balance (AFVirtual.editLayer r kr) t (AFVirtual.editPick p m) x)=
        (t.a-x+(if p.stop=1 then t.l else 0)+max 0 (balance r t p x))-1
      rw [hbal];omega
    · rfl
    · change max 0 (-(balance (AFVirtual.editLayer r kr) t (AFVirtual.editPick p m) x))=max 0 (-(balance r t p x))
      rw [hbal];omega
  · have hc':r.realHole=false:=Bool.eq_false_iff.mpr hc
    have h0:0<p.m:=by simp [balance,hc'] at hs;omega
    let kr:=true
    let m:=p.m-1
    have hm:m≤p.m:=by dsimp [m];omega
    have hd:AFVirtual.removed r p kr m=1:=by
      simp [AFVirtual.removed,AFVirtual.count,AFVirtual.editLayer,AFVirtual.editPick,hc',kr,m];omega
    have gn:=AFVirtual.edit_legal r p kr m t t 0 x hr hm g
    have hbal:=AFVirtual.balance_shift r p kr m t t 0 x hr
    rw [hd] at hbal
    have hprotect:p.stop=1∧p.m>0∧x<2→0<m:=by
      intro h
      obtain ⟨h1,h2,h3⟩:=h
      have hsp:=hs
      simp [balance,hc',h1] at hsp
      dsimp [m];omega
    have hfee:=AFVirtual.fee_removed_side r p kr m t t 0 x 0 hr hm g hprotect
    have hsum:=take_sum_le r.side m p.m hm
    refine ⟨kr,m,hd,gn,?_,by omega⟩
    apply AFStation.state_ext
    · change t.a-x+(if p.stop=1 then t.l else 0)+max 0 (balance (AFVirtual.editLayer r kr) t (AFVirtual.editPick p m) x)=
        (t.a-x+(if p.stop=1 then t.l else 0)+max 0 (balance r t p x))-1
      rw [hbal];omega
    · rfl
    · change max 0 (-(balance (AFVirtual.editLayer r kr) t (AFVirtual.editPick p m) x))=max 0 (-(balance r t p x))
      rw [hbal];omega

-- Immediate or locked erasure at a cut, with an added unused release:
-- exact recovery whenever old erased inventory would still be locked.
-- In the other case it creates only one unit of immediate disadvantage,
-- not an additional debt or a different net balance.
theorem release_replaces_erased
    {r:Layer} {old new:State} {p:Pick} {x:Int} (g:LegalAF r old p x)
    (gn:LegalAF r new p x) (k:Bool)
    (h:out r new p x=reduce (out r old p x) k)
    (hy:p.y<1+p.stop) (ht:r.terminal=false):
    let w:=out r new (moreRelease p) x
    LegalAF r new (moreRelease p) x ∧
      stock w=stock (out r old p x) ∧
      w.b=(out r old p x).b ∧
      (if k then w=out r old p x else
        w.a=(out r old p x).a-1 ∧ w.l=(out r old p x).l+1) ∧
      (fee r (moreRelease p) x:Int)≤(fee r p x:Int)+1 := by
  obtain ⟨g',hr,hfee⟩:=release_plus gn hy ht
  let w:=out r new (moreRelease p) x
  let o:=out r old p x
  change reduce w true=out r new p x at hr
  rw [h] at hr
  change reduce w true=reduce o k at hr
  have ha:=congrArg State.a hr
  have hl:=congrArg State.l hr
  have hb:=congrArg State.b hr
  change LegalAF r new (moreRelease p) x ∧ stock w=stock o ∧ w.b=o.b ∧
      (if k then w=o else w.a=o.a-1∧w.l=o.l+1) ∧ _
  cases k
  · change w.a=o.a-1 at ha
    change w.l-1=o.l at hl
    change w.b=o.b at hb
    simp only [Bool.false_eq_true,if_false]
    refine ⟨g',?_,hb,⟨ha,by omega⟩,hfee⟩
    unfold stock;omega
  · change w.a=o.a at ha
    change w.l-1=o.l-1 at hl
    change w.b=o.b at hb
    simp only [if_true]
    have he:w=o:=AFStation.state_ext w o ha (by omega) hb
    exact ⟨g',by rw [he],hb,he,hfee⟩


def add (t:State) (locked:Bool):State:=
  if locked then {t with l:=t.l+1} else {t with a:=t.a+1}
def nextType (k:Bool) (p:Pick):Bool:=k && !(decide (p.stop=1))
def typeFold : List Raw→Bool→Bool
  | [],k=>k
  | r::rs,k=>typeFold rs (nextType k r.p)

theorem add_step (r:Raw) (t:State) (k:Bool) (g:LegalAF r.r t r.p r.x):
    LegalAF r.r (add t k) r.p r.x ∧
      out r.r (add t k) r.p r.x=add (out r.r t r.p r.x) (nextType k r.p) := by
  obtain ⟨ha,hl,hb⟩:=g.valid
  have hv:Valid (add t k):=by cases k <;> simp [add,Valid] <;> omega
  have hx:=g.available
  have hx':r.x≤(add t k).a:=by cases k <;> simp [add] <;> omega
  refine ⟨⟨hv,g.give,g.capacity,g.parking,g.bit,g.last,g.nonneg,hx',g.use,g.release⟩,?_⟩
  cases k <;> by_cases hs:r.p.stop=1 <;>
    apply AFStation.state_ext <;> simp [out,P2775Temporal.AFBridge.out,add,nextType,balance,hs] <;> omega

theorem cut_added (t:State) (k:Bool):cut (add t k)=cut t+1 := by cases k <;> simp [add,cut,P2775Temporal.AFBridge.cut] <;> omega

theorem add_trace {t u:State} {rs:List Raw} {c:Int} (h:RawTrace t rs u c) (k:Bool):
    RawTrace (add t k) rs (add u (typeFold rs k)) (c+rs.length) := by
  induction h generalizing k with
  | nil t=>simp [typeFold];exact .nil _
  | @cons t r rs u n g h ih=>
    obtain ⟨gn,he⟩:=add_step r t k g
    have ht:=ih (nextType k r.p)
    change RawTrace (add (out r.r t r.p r.x) (nextType k r.p)) rs _ _ at ht
    rw [←he] at ht
    have hr:=RawTrace.cons gn ht
    have hc:=cut_added (out r.r t r.p r.x) (nextType k r.p)
    rw [←he] at hc
    have heq:(fee r.r r.p r.x:Int)+AFSelection.Actual.cut (AFSelection.Actual.out r.r (add t k) r.p r.x)+(n+rs.length)=
      (fee r.r r.p r.x:Int)+AFSelection.Actual.cut (AFSelection.Actual.out r.r t r.p r.x)+n+(r::rs).length:=by
      change (fee r.r r.p r.x:Int)+cut (out r.r (add t k) r.p r.x)+(n+rs.length)=
        (fee r.r r.p r.x:Int)+cut (out r.r t r.p r.x)+n+(r::rs).length
      simp only [List.length_cons,Int.natCast_succ];omega
    rw [←heq]
    exact hr

theorem add_reduce_cancel (t:State) (k:Bool):add (reduce t k) k=t := by
  cases t
  cases k <;> simp [add,reduce] <;> omega

-- If both replacement tokens finish with the same locked/available
-- type, the whole erased window and inserted token cancel exactly.
theorem swap_after_old_erasure {t u:State} {rs:List Raw} {c:Int}
    (h:RawTrace t rs u c) (q:Age) (hq:ageValid q t)
    (desired replacement:Bool) (hp:present (ageFold rs q) desired)
    (hmatch:typeFold rs replacement=desired):
    ∃ k,present q k∧RawTrace (add (reduce t k) replacement) rs u c := by
  obtain ⟨k,hk,hr⟩:=old_removal_trace h q hq desired hp
  have hh:=add_trace hr replacement
  rw [hmatch,add_reduce_cancel,show c-rs.length+rs.length=c by omega] at hh
  exact ⟨k,hk,hh⟩

-- One reverse step: either an inherited token can be erased at the
-- preceding state, or the token was created locally as a release or
-- surplus initial supplier. In the birth case a physically valid
-- layer edit may omit one original centre; its side depths are unchanged.
theorem remove_one_step {r:Raw} {t:State} (g:LegalAF r.r t r.p r.x)
    (desired:Bool) (hp:present (initial (out r.r t r.p r.x)) desired):
    (∃ k,present (initial t) k∧LegalAF r.r (reduce t k) r.p r.x∧
      out r.r (reduce t k) r.p r.x=reduce (out r.r t r.p r.x) desired) ∨
    (∃ keep p',LegalAF (AFVirtual.editLayer r.r keep) t p' r.x∧
      out (AFVirtual.editLayer r.r keep) t p' r.x=reduce (out r.r t r.p r.x) desired∧
      fee (AFVirtual.editLayer r.r keep) p' r.x≤fee r.r r.p r.x) := by
  by_cases hold:present (ageStep r (initial t)) desired
  · exact .inl (old_removal_step r (initial t) t g (initial_valid t g.valid) desired hold)
  · right
    cases desired with
    | true=>
      have hy:0<r.p.y:=by
        simp [present,initial,ageStep,out,P2775Temporal.AFBridge.out] at hp hold
        by_cases hs:r.p.stop=1 <;> simp [hs] at hp hold <;> omega
      obtain ⟨gn,he,hf⟩:=release_minus g hy
      have hsame:AFVirtual.editLayer r.r true=r.r:=by cases r.r;simp [AFVirtual.editLayer]
      exact ⟨true,lessRelease r.p,by rwa [hsame],by rwa [hsame],by rwa [hsame]⟩
    | false=>
      have hs:0<balance r.r t r.p r.x:=by
        have hx:=g.available
        have hX:=g.nonneg
        simp [present,initial,ageStep,out,P2775Temporal.AFBridge.out] at hp hold
        have hm:min t.a r.x=r.x:=by omega
        rw [hm] at hold
        omega
      obtain ⟨keep,m,hd,gn,he,hf⟩:=surplus_birth_remove g hs
      exact ⟨keep,AFVirtual.editPick r.p m,gn,he,hf⟩

-- The modified raw layers keep the exact original row geometry, except
-- for optional deletion of a white center. The number of layers is
-- unchanged. All changes to spend/release/side quota are explicit in ps.
inductive Geometry : List Raw→List Raw→Prop
  | nil:Geometry [] []
  | cons {r p rs ps} (keep:Bool) (h:p.r=AFVirtual.editLayer r.r keep):
      Geometry rs ps→Geometry (r::rs) (p::ps)

theorem geometry_length {rs ps:List Raw} (h:Geometry rs ps):rs.length=ps.length := by
  induction h <;> simp_all

-- Reverse retirement of any unit of stock in a concrete AF prefix.
-- If it existed at the very start, the caller must refund one real
-- entry source (and must not refund a virtual probe token). Otherwise
-- its release/surplus birth is explicitly removed. Any omitted center
-- is visible in Geometry, to be handled by the old physical proof.
theorem retire_trace {t u:State} {rs:List Raw} {c:Int}
    (h:RawTrace t rs u c) (hv:Valid t)
    (desired:Bool) (hp:present (initial u) desired):
    ∃ start ps d,RawTrace start ps (reduce u desired) d ∧ Geometry rs ps ∧
      (start=t∨∃ k,present (initial t) k∧start=reduce t k) ∧
      Valid start ∧ d≤c := by
  induction h with
  | nil t=>
    exact ⟨reduce t desired,[],0,.nil _,.nil,.inr ⟨desired,hp,rfl⟩,
      reduce_valid (initial t) t desired (initial_valid t hv) hv hp,by omega⟩
  | @cons t r rs u n g h ih=>
    let oldOut:=out r.r t r.p r.x
    have hold:Valid oldOut:=out_valid g
    obtain ⟨start,ps,d,ht,hgeo,hstart,hv',hcost⟩:=ih hold hp
    have hsame:AFVirtual.editLayer r.r true=r.r:=by cases r.r;simp [AFVirtual.editLayer]
    rcases hstart with he|⟨k,hk,he⟩
    · rw [he] at ht
      exact ⟨t,r::ps,_,.cons g ht,.cons true hsame.symm hgeo,.inl rfl,hv,by omega⟩
    · rw [he] at ht
      rcases remove_one_step g k hk with ⟨j,hj,gn,he'⟩|⟨keep,p',gn,he',hfee⟩
      · rw [←he'] at ht
        have hcut:=cut_reduced oldOut k
        change cut (reduce (out r.r t r.p r.x) k)=cut oldOut-1 at hcut
        rw [←he'] at hcut
        refine ⟨reduce t j,r::ps,_,.cons gn ht,.cons true hsame.symm hgeo,
          .inr ⟨j,hj,rfl⟩,gn.valid,?_⟩
        change (fee r.r r.p r.x:Int)+cut (out r.r (reduce t j) r.p r.x)+d≤
          (fee r.r r.p r.x:Int)+cut oldOut+n
        omega
      · let r':Raw:=⟨AFVirtual.editLayer r.r keep,p',r.x⟩
        rw [←he'] at ht
        have hcut:=cut_reduced oldOut k
        change cut (reduce (out r.r t r.p r.x) k)=cut oldOut-1 at hcut
        rw [←he'] at hcut
        refine ⟨t,r'::ps,_,RawTrace.cons gn ht,.cons keep rfl hgeo,.inl rfl,hv,?_⟩
        change (fee (AFVirtual.editLayer r.r keep) p' r.x:Int)+
          cut (out (AFVirtual.editLayer r.r keep) t p' r.x)+d≤
          (fee r.r r.p r.x:Int)+cut oldOut+n
        omega


theorem add_inverse_reduce (v w:State) (k:Bool) (h:reduce w k=v):w=add v k := by
  rw [←h,add_reduce_cancel]

theorem layer_map_release (rs tail:List Raw) (q:Raw):
    (rs++⟨q.r,moreRelease q.p,q.x⟩::tail).map Raw.r=(rs++q::tail).map Raw.r := by
  simp [List.map_append]

-- A missing release can replace a sufficiently old token of matching
-- final type. The whole window is replayed, all original tasks are
-- retained, and the exact old endpoint state is recovered.
-- The only extra local fee is <=1; older crossing charges are saved.
theorem replace_old_missing_release {t u:State} {rs tail:List Raw} {q:Raw} {c:Int}
    (h:RawTrace t (rs++q::tail) u c)
    (hv:Valid t) (hy:q.p.y<1+q.p.stop) (ht:q.r.terminal=false)
    (matchOld:present (ageFold (rs++q::tail) (initial t)) (typeFold tail true)):
    ∃ k d,present (initial t) k ∧
      RawTrace (reduce t k) (rs++⟨q.r,moreRelease q.p,q.x⟩::tail) u d ∧
      d≤c-(rs.length:Int)+1 := by
  let desired:=typeFold tail true
  obtain ⟨k,hk,hr⟩:=old_removal_trace h (initial t) (initial_valid t hv) desired matchOld
  obtain ⟨mid,a,b,hfront,hback,hfee⟩:=AFSelection.Actual.raw_split hr
  cases hback with
  | @cons _ _ _ _ n g htail=>
    obtain ⟨gn,hred,hyfee⟩:=release_plus g hy ht
    have he:add (out q.r mid q.p q.x) true=out q.r mid (moreRelease q.p) q.x:=
      (add_inverse_reduce _ _ true hred).symm
    have hadd:=add_trace htail true
    change RawTrace (add (out q.r mid q.p q.x) true) tail
      (add (reduce u desired) desired) (n+tail.length) at hadd
    rw [he,add_reduce_cancel] at hadd
    have hcut:=cut_added (out q.r mid q.p q.x) true
    rw [he] at hcut
    let q':Raw:=⟨q.r,moreRelease q.p,q.x⟩
    have hback':RawTrace mid (q'::tail) u ((fee q.r (moreRelease q.p) q.x:Int)+
      cut (out q.r mid (moreRelease q.p) q.x)+n+tail.length):=by
      have hh:=@RawTrace.cons mid q' tail u (n+tail.length) gn hadd
      simpa [Int.add_assoc,AFSelection.Actual.cut,AFSelection.Actual.out,cut,out] using hh
    have hwhole:=AFShort.rawTrace_append hfront hback'
    refine ⟨k,_,hk,hwhole,?_⟩
    simp only [List.length_append,List.length_cons,Int.natCast_add,Int.natCast_succ] at hfee
    change c-((rs.length:Int)+(tail.length:Int)+1)=a+((fee q.r q.p q.x:Int)+cut (out q.r mid q.p q.x)+n) at hfee
    omega

-- If at least one later parking occurs, all inherited old lock tokens
-- and the new release have become immediately available by the endpoint.
theorem typeFold_false_after_park (rs:List Raw) (k:Bool) (hp:∃ r∈rs,r.p.stop=1):
    typeFold rs k=false := by
  have hfalse:∀ rs,typeFold rs false=false:=by
    intro rs;induction rs with
    | nil=>rfl
    | cons r rs ih=>simp [typeFold,nextType,ih]
  induction rs generalizing k with
  | nil=>simp at hp
  | cons r rs ih=>
    obtain ⟨r',hm,hs⟩:=hp
    rcases List.mem_cons.mp hm with rfl|hm
    · simp [typeFold,nextType,hs,hfalse]
    · exact ih _ ⟨r',hm,hs⟩

theorem ageFold_zero_lock_after_park (rs:List Raw) (q:Age) (hp:∃ r∈rs,r.p.stop=1):
    (ageFold rs q).l=0 := by
  have hzero:∀ rs q,q.l=0→(ageFold rs q).l=0:=by
    intro rs;induction rs with
    | nil=>intro q hq;exact hq
    | cons r rs ih=>
      intro q hq
      exact ih _ (by simp [ageStep,hq])
  induction rs generalizing q with
  | nil=>simp at hp
  | cons r rs ih=>
    obtain ⟨r',hm,hs⟩:=hp
    rcases List.mem_cons.mp hm with rfl|hm
    · exact hzero rs (ageStep r' q) (by change (if r'.p.stop=1 then 0 else q.l)=0; simp [hs])
    · exact ih _ ⟨r',hm,hs⟩

theorem missing_release_if_later_park {t u:State} {rs tail:List Raw} {q:Raw} {c:Int}
    (h:RawTrace t (rs++q::tail) u c)
    (hv:Valid t) (hy:q.p.y<1+q.p.stop) (ht:q.r.terminal=false)
    (laterPark:∃ r∈tail,r.p.stop=1)
    (large:3*(weight (rs++q::tail):Int)<stock u):
    ∃ k d,present (initial t) k ∧
      RawTrace (reduce t k) (rs++⟨q.r,moreRelease q.p,q.x⟩::tail) u d ∧
      d≤c-(rs.length:Int)+1 := by
  have hp:∃ r∈(rs++q::tail),r.p.stop=1:=by
    obtain ⟨r,hm,hs⟩:=laterPark
    exact ⟨r,List.mem_append.mpr (.inr (List.mem_cons.mpr (.inr hm))),hs⟩
  have hlock:=ageFold_zero_lock_after_park (rs++q::tail) (initial t) hp
  have htype:=typeFold_false_after_park tail true laterPark
  obtain ⟨k,hk⟩:=older_inventory_exists h hv large
  have ha:present (ageFold (rs++q::tail) (initial t)) false:=by
    cases k
    · exact hk
    · change 0<(ageFold (rs++q::tail) (initial t)).l at hk
      omega
  apply replace_old_missing_release h hv hy ht
  rwa [htype]

end AFAge

#print axioms AFAge.initial_valid
#print axioms AFAge.age_step_valid
#print axioms AFAge.age_step_total
#print axioms AFAge.age_birth_bound
#print axioms AFAge.age_fold_valid
#print axioms AFAge.age_fold_birth_bound
#print axioms AFAge.reduce_valid
#print axioms AFAge.cut_reduced
#print axioms AFAge.reduce_copy_legal
#print axioms AFAge.old_removal_step
#print axioms AFAge.old_removal_trace
#print axioms AFAge.older_inventory_exists
#print axioms AFAge.erase_older_inventory
#print axioms AFAge.release_minus
#print axioms AFAge.release_plus
#print axioms AFAge.take_sum_le
#print axioms AFAge.surplus_birth_remove
#print axioms AFAge.release_replaces_erased
#print axioms AFAge.add_step
#print axioms AFAge.cut_added
#print axioms AFAge.add_trace
#print axioms AFAge.add_reduce_cancel
#print axioms AFAge.swap_after_old_erasure
#print axioms AFAge.remove_one_step
#print axioms AFAge.geometry_length
#print axioms AFAge.retire_trace
#print axioms AFAge.add_inverse_reduce
#print axioms AFAge.layer_map_release
#print axioms AFAge.replace_old_missing_release
#print axioms AFAge.typeFold_false_after_park
#print axioms AFAge.ageFold_zero_lock_after_park
#print axioms AFAge.missing_release_if_later_park
