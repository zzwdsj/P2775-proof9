import AFAge
import AFPhysicalFinal
namespace AFSaturation
open P2775Temporal P2775Staged
open P2775Temporal.Scan
open P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)
open AFShort (stock weight)
abbrev out := P2775Temporal.AFBridge.out
abbrev cut := P2775Temporal.AFBridge.cut
def shifted (t:State) (k:Int):State:={t with a:=t.a-1,l:=t.l+k}
def extraPark (p:Pick):Pick:={p with stop:=1,y:=p.y+1}
def samePark (p:Pick):Pick:={p with stop:=1}

-- Missing release substitutes one old immediate unit; next original nonparking
-- station can unlock it for at most four additional local moves.
theorem active_park_missing {r:Layer} {t:State} {p:Pick} {x:Int}
    (g:LegalAF r t p x) (hs:p.stop=0) (hx:x=1) (ha:3≤t.a)
    (hl:1≤t.l) (hc:1≤r.canStop) (ht:r.terminal=false):
    LegalAF r (shifted t 1) (extraPark p) 2 ∧
      Dom (out r (shifted t 1) (extraPark p) 2) (out r t p x) ∧
      (fee r (extraPark p) 2:Int)≤fee r p x+4 := by
  have hy:=g.release
  have hv:=g.valid
  have hvb:=hv.2.2
  have hb:balance r (shifted t 1) (extraPark p) 2=balance r t p x:=by
    simp [balance,shifted,extraPark,hs,hx] <;> omega
  refine ⟨⟨?_,g.give,g.capacity,hc,by simp [extraPark],?_,by omega,?_,by simp [extraPark],?_⟩,?_,?_⟩
  · simp [Valid,shifted];omega
  · intro h;rw [ht] at h;contradiction
  · simp [shifted];omega
  · simp [extraPark];omega
  · have hn:=AFShort.step_net r t p x g
    unfold Dom
    constructor
    · simp only [out,P2775Temporal.AFBridge.out,hb];omega
    constructor
    · simp [out,P2775Temporal.AFBridge.out,shifted,extraPark,hs];omega
    · unfold P2775Temporal.AFBridge.net
      simp only [out,P2775Temporal.AFBridge.out,hb]; simp [shifted,extraPark,hs,hx];omega
  · simp [fee,extraPark,hs,hx]
    split <;> split <;> omega

-- Original parked station: a single recently released lock replaces one old
-- immediate token, with exact endpoint and fee.
theorem zero_lock_parked {r:Layer} {t:State} {p:Pick} {x:Int}
    (g:LegalAF r t p x) (hs:p.stop=1) (ha:3≤t.a) (hl:t.l=0):
    LegalAF r (shifted t 1) p x ∧
      out r (shifted t 1) p x=out r t p x := by
  have hv:=g.valid
  have hvb:=hv.2.2
  have hu:=g.use
  have hb:balance r (shifted t 1) p x=balance r t p x:=rfl
  refine ⟨⟨?_,g.give,g.capacity,g.parking,g.bit,g.last,g.nonneg,?_,g.use,g.release⟩,?_⟩
  · simp [Valid,shifted];omega
  · simp [shifted];omega
  · apply AFStation.state_ext <;> simp only [out,P2775Temporal.AFBridge.out,hb] <;> simp [shifted,hs] <;> omega

-- Original nonparking station and zero lock: add two recent locked tokens,
-- retire an old immediate source, and use one more old immediate for the
-- added parking demand. The exact old state is recovered.
theorem zero_lock_active {r:Layer} {t:State} {p:Pick} {x:Int}
    (g:LegalAF r t p x) (hs:p.stop=0) (hx:x=1) (ha:3≤t.a)
    (hl:t.l=0) (hc:1≤r.canStop) (ht:r.terminal=false):
    LegalAF r (shifted t 2) (samePark p) 2 ∧
      out r (shifted t 2) (samePark p) 2=out r t p x ∧
      (fee r (samePark p) 2:Int)≤fee r p x+3 := by
  have hv:=g.valid
  have hvb:=hv.2.2
  have hy:=g.release
  have hb:balance r (shifted t 2) (samePark p) 2=balance r t p x:=by
    simp [balance,shifted,samePark,hs,hx] <;> omega
  refine ⟨⟨?_,g.give,g.capacity,hc,by simp [samePark],?_,by omega,?_,by simp [samePark],?_⟩,?_,?_⟩
  · simp [Valid,shifted];omega
  · intro h;rw [ht] at h;contradiction
  · simp [shifted];omega
  · simp [samePark];omega
  · apply AFStation.state_ext <;> simp only [out,P2775Temporal.AFBridge.out,hb] <;> simp [shifted,samePark,hs,hx,hl] <;> omega
  · simp [fee,samePark,hs,hx]
    omega

theorem zero_lock_missing {r:Layer} {t:State} {p:Pick} {x:Int}
    (g:LegalAF r t p x) (h:(out r t p x).l=0):
    p.y=0∧(p.stop=1∨t.l=0) := by
  have hv:=g.valid.2.1
  simp [out,P2775Temporal.AFBridge.out] at h
  by_cases hs:p.stop=1 <;> simp [hs] at h ⊢ <;> omega

-- If the endpoint still holds many locked units, at least one old locked
-- token survives even when no later parking occurs.
theorem old_locked_exists {t u:State} {rs:List Raw} {c:Int}
    (h:RawTrace t rs u c) (hv:Valid t) (large:3*(weight rs:Int)<u.l):
    AFAge.present (AFAge.ageFold rs (AFAge.initial t)) true := by
  have hb:=AFAge.age_fold_birth_bound h _ (AFAge.initial_valid t hv)
  have ha:=AFAge.age_fold_valid h _ (AFAge.initial_valid t hv)
  have he:stock t=AFAge.ageTotal (AFAge.initial t):=rfl
  rw [←he] at hb
  unfold AFAge.present AFAge.ageTotal at *
  simp only [if_true]
  unfold stock at hb
  unfold AFAge.ageValid at ha
  omega
-- With <=1 protected centre and <=1 virtual initial token, the set of
-- refundable/real tokens can be tracked without any implementation state.
def safeStep (guard:Bool) (r:Raw) (t:State) (q:AFAge.Age):AFAge.Age :=
  let old:=AFAge.ageStep r q
  ⟨old.a+max 0 (balance r.r t r.p r.x-(if guard && r.r.realHole then 1 else 0)),
   old.l+r.p.y⟩

theorem safe_step_valid (guard:Bool) (r:Raw) (t:State) (q:AFAge.Age)
    (g:LegalAF r.r t r.p r.x) (h:AFAge.ageValid q t):
    AFAge.ageValid (safeStep guard r t q) (out r.r t r.p r.x) := by
  have h0:=AFAge.age_step_valid r q t g h
  have hx:=g.available
  have hX:=g.nonneg
  obtain ⟨ha,hl,hqa,hql⟩:=h
  unfold AFAge.ageValid safeStep AFAge.ageStep out P2775Temporal.AFBridge.out
  by_cases hs:r.p.stop=1 <;> simp [hs] <;>
    cases guard <;> cases r.r.realHole <;> simp <;> omega

theorem safe_step_loss (guard:Bool) (r:Raw) (t:State) (q:AFAge.Age)
    (g:LegalAF r.r t r.p r.x) (h:AFAge.ageValid q t):
    stock (out r.r t r.p r.x)-AFAge.ageTotal (safeStep guard r t q)
      ≤ stock t-AFAge.ageTotal q+(if guard then 1 else 0) := by
  have hx:=g.available
  obtain ⟨ha,hl,hqa,hql⟩:=h
  unfold safeStep AFAge.ageTotal AFAge.ageStep stock out P2775Temporal.AFBridge.out
  by_cases hs:r.p.stop=1 <;> simp [hs] <;>
    cases guard <;> cases r.r.realHole <;> simp <;> omega

-- If protected first centre cannot be changed, remove an ordinary side
-- supplier instead; positive safe surplus guarantees that the direct
-- discount remains available and the signed balance stays nonnegative.
theorem protected_surplus_remove {r:Layer} {t:State} {p:Pick} {x:Int}
    (g:LegalAF r t p x)
    (hs:(if r.realHole then 1 else 0)<balance r t p x):
    ∃ p',LegalAF r t p' x ∧
      out r t p' x=AFAge.reduce (out r t p x) false ∧ fee r p' x≤fee r p x := by
  have hr:AFVirtual.Rel t t 0:=⟨g.valid,g.valid,by omega,rfl,by omega,by omega⟩
  have hx:=g.use
  have hb:=g.valid.2.2
  have hbit:=g.bit
  have hhole:(r.realHole.toNat:Int)=(if r.realHole then 1 else 0):=by cases r.realHole <;> simp
  have h0:0<p.m:=by unfold balance at hs;omega
  let m:=p.m-1
  have hm:m≤p.m:=by dsimp [m];omega
  have hsame:AFVirtual.editLayer r true=r:=by cases r;simp [AFVirtual.editLayer]
  have hd:AFVirtual.removed r p true m=1:=by
    simp [AFVirtual.removed,AFVirtual.count,AFVirtual.editLayer,AFVirtual.editPick,m];omega
  have gn:=AFVirtual.edit_legal r p true m t t 0 x hr hm g
  have hbal:=AFVirtual.balance_shift r p true m t t 0 x hr
  rw [hd,hsame] at hbal
  have hprotect:p.stop=1∧p.m>0∧x<2→0<m:=by
    intro h
    obtain ⟨h1,h2,h3⟩:=h
    unfold balance at hs
    dsimp [m];omega
  have hfee:=AFVirtual.fee_removed_side r p true m t t 0 x 0 hr hm g hprotect
  have hsum:=AFAge.take_sum_le r.side m p.m hm
  rw [hsame] at gn hfee
  refine ⟨AFVirtual.editPick p m,gn,?_,by omega⟩
  apply AFStation.state_ext
  · change t.a-x+(if p.stop=1 then t.l else 0)+max 0 (balance r t (AFVirtual.editPick p m) x)=
        (t.a-x+(if p.stop=1 then t.l else 0)+max 0 (balance r t p x))-1
    rw [hbal];omega
  · rfl
  · change max 0 (-(balance r t (AFVirtual.editPick p m) x))=max 0 (-(balance r t p x))
    rw [hbal];omega

-- Retirement source either comes from the protected-safe inherited pool,
-- or is explicitly removed at this layer; first layer never edits centre.
theorem safe_remove_step {r:Raw} {t:State} {q:AFAge.Age} (guard:Bool)
    (g:LegalAF r.r t r.p r.x) (h:AFAge.ageValid q t) (desired:Bool)
    (hp:AFAge.present (safeStep guard r t q) desired):
    (∃ k,AFAge.present q k∧LegalAF r.r (AFAge.reduce t k) r.p r.x∧
      out r.r (AFAge.reduce t k) r.p r.x=AFAge.reduce (out r.r t r.p r.x) desired) ∨
    (∃ keep p',(guard=true→keep=true)∧
      LegalAF (AFVirtual.editLayer r.r keep) t p' r.x∧
      out (AFVirtual.editLayer r.r keep) t p' r.x=AFAge.reduce (out r.r t r.p r.x) desired∧
      fee (AFVirtual.editLayer r.r keep) p' r.x≤fee r.r r.p r.x) := by
  by_cases hold:AFAge.present (AFAge.ageStep r q) desired
  · exact .inl (AFAge.old_removal_step r q t g h desired hold)
  · right
    have hsame:AFVirtual.editLayer r.r true=r.r:=by cases r.r;simp [AFVirtual.editLayer]
    cases desired with
    | true=>
      have hy:0<r.p.y:=by simp [safeStep,AFAge.present] at hp hold;omega
      obtain ⟨gn,he,hf⟩:=AFAge.release_minus g hy
      exact ⟨true,AFAge.lessRelease r.p,by simp,by rwa [hsame],by rwa [hsame],by rwa [hsame]⟩
    | false=>
      have hs:0<max 0 (balance r.r t r.p r.x-(if guard && r.r.realHole then 1 else 0)):=by
        change 0<(AFAge.ageStep r q).a+max 0 (balance r.r t r.p r.x-(if guard && r.r.realHole then 1 else 0)) at hp
        change ¬0<(AFAge.ageStep r q).a at hold
        omega
      cases guard with
      | false=>
        have hs':0<balance r.r t r.p r.x:=by simp at hs;omega
        obtain ⟨keep,m,_,gn,he,hf⟩:=AFAge.surplus_birth_remove g hs'
        exact ⟨keep,AFVirtual.editPick r.p m,by simp,gn,he,hf⟩
      | true=>
        have hs':(if r.r.realHole then 1 else 0)<balance r.r t r.p r.x:=by simp at hs;omega
        obtain ⟨p',gn,he,hf⟩:=protected_surplus_remove g hs'
        exact ⟨true,p',by simp,by rwa [hsame],by rwa [hsame],by rwa [hsame]⟩
-- Genuine raw trace enriched only for the proof with the safe-token count.
inductive SafeTrace : Bool→State→AFAge.Age→List Raw→State→AFAge.Age→Int→Prop
  | nil (guard:Bool) (t:State) (q:AFAge.Age):SafeTrace guard t q [] t q 0
  | cons {guard t q r rs u v c} (g:LegalAF r.r t r.p r.x)
      (tail:SafeTrace false (out r.r t r.p r.x) (safeStep guard r t q) rs u v c):
      SafeTrace guard t q (r::rs) u v ((fee r.r r.p r.x:Int)+cut (out r.r t r.p r.x)+c)

inductive SafeGeometry : Bool→List Raw→List Raw→Prop
  | nil (guard:Bool):SafeGeometry guard [] []
  | cons {guard r p rs ps} (keep:Bool) (h:p.r=AFVirtual.editLayer r.r keep)
      (protect:guard=true→keep=true):SafeGeometry false rs ps→SafeGeometry guard (r::rs) (p::ps)

theorem safe_geometry {guard:Bool} {rs ps:List Raw} (h:SafeGeometry guard rs ps):
    AFAge.Geometry rs ps := by
  induction h with
  | nil=>exact .nil
  | cons keep he _ _ ih=>exact .cons keep he ih

theorem safe_geometry_head {r p:Raw} {rs ps:List Raw} (h:SafeGeometry true (r::rs) (p::ps)):
    p.r=r.r := by
  cases h with
  | cons keep he hp _=>
    have h1:=hp rfl
    rw [h1] at he
    have hsame:AFVirtual.editLayer r.r true=r.r:=by cases r.r;simp [AFVirtual.editLayer]
    exact he.trans hsame

theorem safe_trace_exists {t u:State} {rs:List Raw} {c:Int}
    (h:RawTrace t rs u c) (guard:Bool) (q:AFAge.Age):
    ∃ v,SafeTrace guard t q rs u v c := by
  induction h generalizing q guard with
  | nil=>exact ⟨q,.nil _ _ _⟩
  | @cons t r rs u c g h ih=>
    obtain ⟨v,hv⟩:=ih false (safeStep guard r t q)
    exact ⟨v,.cons g hv⟩

theorem safe_trace_bound {guard:Bool} {t u:State} {q v:AFAge.Age} {rs:List Raw} {c:Int}
    (h:SafeTrace guard t q rs u v c) (hq:AFAge.ageValid q t):
    AFAge.ageValid v u ∧ stock u-AFAge.ageTotal v≤stock t-AFAge.ageTotal q+(if guard then 1 else 0) := by
  induction h with
  | nil=>exact ⟨hq,by split <;> omega⟩
  | @cons guard t q r rs u v c g tail ih=>
    have he:=safe_step_valid guard r t q g hq
    have hb:=safe_step_loss guard r t q g hq
    obtain ⟨hv,hl⟩:=ih he
    simp at hl
    exact ⟨hv,by omega⟩

theorem retire_safe_trace {guard:Bool} {t u:State} {q v:AFAge.Age} {rs:List Raw} {c:Int}
    (h:SafeTrace guard t q rs u v c) (hv:Valid t) (hq:AFAge.ageValid q t)
    (desired:Bool) (hp:AFAge.present v desired):
    ∃ start ps d,RawTrace start ps (AFAge.reduce u desired) d ∧ SafeGeometry guard rs ps ∧
      (start=t∨∃ k,AFAge.present q k∧start=AFAge.reduce t k) ∧
      Valid start ∧ d≤c := by
  induction h with
  | nil guard t q=>
    exact ⟨AFAge.reduce t desired,[],0,.nil _,.nil guard,.inr ⟨desired,hp,rfl⟩,
      AFAge.reduce_valid q t desired hq hv hp,by omega⟩
  | @cons guard t q r rs u v c g tail ih=>
    let oldOut:=out r.r t r.p r.x
    have hold:Valid oldOut:=out_valid g
    have hq':AFAge.ageValid (safeStep guard r t q) oldOut:=safe_step_valid guard r t q g hq
    obtain ⟨start,ps,d,ht,hgeo,hstart,hv',hcost⟩:=ih hold hq' hp
    have hsame:AFVirtual.editLayer r.r true=r.r:=by cases r.r;simp [AFVirtual.editLayer]
    rcases hstart with he|⟨k,hk,he⟩
    · rw [he] at ht
      exact ⟨t,r::ps,_,.cons g ht,.cons true hsame.symm (by simp) hgeo,.inl rfl,hv,by change (fee r.r r.p r.x:Int)+cut (out r.r t r.p r.x)+d≤(fee r.r r.p r.x:Int)+cut (out r.r t r.p r.x)+c;omega⟩
    · rw [he] at ht
      rcases safe_remove_step guard g hq k hk with ⟨j,hj,gn,he'⟩|⟨keep,p',hprotect,gn,he',hfee⟩
      · rw [←he'] at ht
        have hcut:=AFAge.cut_reduced oldOut k
        change cut (AFAge.reduce (out r.r t r.p r.x) k)=cut oldOut-1 at hcut
        rw [←he'] at hcut
        refine ⟨AFAge.reduce t j,r::ps,_,.cons gn ht,.cons true hsame.symm (by simp) hgeo,
          .inr ⟨j,hj,rfl⟩,gn.valid,?_⟩
        change (fee r.r r.p r.x:Int)+cut (out r.r (AFAge.reduce t j) r.p r.x)+d≤
          (fee r.r r.p r.x:Int)+cut oldOut+c
        omega
      · let r':Raw:=⟨AFVirtual.editLayer r.r keep,p',r.x⟩
        rw [←he'] at ht
        have hcut:=AFAge.cut_reduced oldOut k
        change cut (AFAge.reduce (out r.r t r.p r.x) k)=cut oldOut-1 at hcut
        rw [←he'] at hcut
        refine ⟨t,r'::ps,_,RawTrace.cons gn ht,.cons keep rfl hprotect hgeo,.inl rfl,hv,?_⟩
        change (fee (AFVirtual.editLayer r.r keep) p' r.x:Int)+
          cut (out (AFVirtual.editLayer r.r keep) t p' r.x)+d≤
          (fee r.r r.p r.x:Int)+cut oldOut+c
        omega

-- Actual arithmetic entry supplies the refundable pool. probeQ is at most
-- one virtual token; it is never counted as refundable.
def entrySafe (t:EntryState):AFAge.Age:=⟨t.a,t.l⟩
theorem entry_safe_bound (t:EntryState) (hb:t.b≤0):
    AFAge.ageValid (entrySafe t) (P2775Temporal.AFBridge.initial t) ∧
      stock (P2775Temporal.AFBridge.initial t)-AFAge.ageTotal (entrySafe t)≤1 := by
  unfold AFAge.ageValid entrySafe P2775Temporal.AFBridge.initial stock AFAge.ageTotal
  cases hn:t.need <;> by_cases hz:t.b=0 <;> simp [hn,hz,norm,probeSeed,probeQ] <;> omega

def refundState (t:EntryState) (k:Bool):EntryState :=
  if k then {t with l:=t.l-1} else {t with a:=t.a-1}

theorem refund_initial (t:EntryState) (k:Bool)
    (hp:AFAge.present (entrySafe t) k):
    P2775Temporal.AFBridge.initial (refundState t k)=
      AFAge.reduce (P2775Temporal.AFBridge.initial t) k := by
  cases k <;> cases hn:t.need <;> by_cases hz:t.b=0 <;>
    apply AFStation.state_ext <;>
    simp [AFAge.present,entrySafe,refundState,P2775Temporal.AFBridge.initial,AFAge.reduce,hn,norm,probeSeed,probeQ,hz] at hp ⊢ <;> omega

open P2775Temporal P2775Tree
theorem refund_offer {T:RootedTree} {s p:Nat} {A:Holes} {t:EntryState}
    (off:ArithmeticOffer T s A t p) (k:Bool) (hp:AFAge.present (entrySafe t) k):
    ∃ p',ArithmeticOffer T s A (refundState t k) p' ∧ p'<p := by
  cases k
  · have h:0<t.a:=by simpa [AFAge.present,entrySafe] using hp
    obtain ⟨p',ho,hc⟩:=off.refund (a:=t.a-1) (l:=t.l) (by omega) (by omega)
    exact ⟨p',by simpa [refundState] using ho,by omega⟩
  · have h:0<t.l:=by simpa [AFAge.present,entrySafe] using hp
    obtain ⟨p',ho,hc⟩:=off.refund (a:=t.a) (l:=t.l-1) (by omega) (by omega)
    exact ⟨p',by simpa [refundState] using ho,by omega⟩

open P2775Concrete AFBoard
open AFVirtual (Edit)

theorem safe_edits {guard:Bool} {rs ps:List Raw} (h:SafeGeometry guard rs ps)
    (hguard:guard=false→1∉rs.map (fun r=>r.r.idx))
    (htail:1∉rs.tail.map (fun r=>r.r.idx)):
    ∃ es:List Edit,rawLayers es=rs.map Raw.r ∧
      AFSelection.Actual.editedLayers es=ps.map Raw.r ∧ 1∉ids es := by
  induction h with
  | nil=>exact ⟨[],rfl,rfl,by simp [ids]⟩
  | @cons guard r p rs ps keep he hprotect tail ih=>
    have htail':1∉rs.map (fun r=>r.r.idx):=by simpa using htail
    obtain ⟨es,hr,hs,hids⟩:=ih (fun _=>htail') (by
      intro h
      have hm:=List.mem_map.mp h
      obtain ⟨r',hm,heq⟩:=hm
      exact htail' (List.mem_map.mpr ⟨r',List.mem_of_mem_tail hm,heq⟩))
    let e:Edit:=⟨r.r,r.p,r.x,keep,r.p.m⟩
    refine ⟨e::es,?_,?_,?_⟩
    · simp [rawLayers,e,←hr]
    · simp [AFSelection.Actual.editedLayers,e,he,←hs]
    · by_cases hg:guard=true
      · have hk:=hprotect hg
        simpa [ids,e,hk] using hids
      · have hg':guard=false:=Bool.eq_false_iff.mpr hg
        have hidx:r.r.idx≠1:=by
          intro h1
          apply hguard hg'
          simp [h1]
        cases keep
        · simp [ids,e,Ne.symm hidx] at hids ⊢
          exact hids
        · simpa [ids,e] using hids

-- A complete edited path, with an unchanged entrance geometry and a
-- legitimate (possibly refunded) arithmetic offer, lifts back to an
-- original physical solution at no larger budget.
theorem edited_complete_lift {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (es:List Edit) (post:List Layer)
    (hr:rows T s A=rawLayers es++post) (h1:1∉ids es)
    (t:EntryState) (p f:Nat) (off:ArithmeticOffer T s A t p)
    (g:∃ c≤(f:Int),Run (P2775Temporal.AFBridge.initial t)
      (AFSelection.Actual.editedLayers es++post) c):
    ∃ n,SolvesWithin T ⟨s,A⟩ n ∧ n≤p+f+T.dep s := by
  let B:=restoredBoard T s A (ids es)
  by_cases heq:B=A
  · have hm:=physical_rows_partition T s A vs [] post es (by simpa using hr)
    change rows T s B=[]++AFSelection.Actual.editedLayers es++post at hm
    rw [heq] at hm
    have gg:∃ c≤(f:Int),Run (P2775Temporal.AFBridge.initial t) (rows T s A) c:=by
      simp only [List.nil_append] at hm
      rw [hm];exact g

    have vi:Valid (P2775Temporal.AFBridge.initial t):=by unfold P2775Temporal.AFBridge.initial;exact norm_valid _
    have hg:∃ c≤(f:Int),GreedyRun (P2775Temporal.AFBridge.initial t) (rows T s A) c:=
      (greedy_budget_iff vi f).mp gg
    have hf:AFBudget T ⟨s,A⟩ (p+f+T.dep s):=⟨t,p,f,off,hg,by simp⟩
    exact ⟨_,(solves_af_iff (W:=⟨s,A⟩) vs va ha _).mpr (.inr ⟨ns,hf⟩),by omega⟩
  · have hdiff:∃ x,B x≠A x:=by
      classical
      by_cases h:∃ x,B x≠A x
      · exact h
      · exfalso
        apply heq
        funext x
        by_cases hx:B x=A x
        · exact hx
        · exact False.elim (h ⟨x,hx⟩)
    obtain ⟨x,hx⟩:=hdiff
    have hbsub:=board_subset T s A (ids es) x
    have hx':B x=false:=by
      cases he:B x
      · rfl
      · have ha':A x=true:=hbsub he
        exact False.elim (hx (he.trans ha'.symm))
    have hxA:A x=true:=by cases h:A x <;> simp_all
    have hb: t.b≤0:=(offer_flags off).1
    have g':∃ c≤(f:Int),Run
      (if t.need then norm (probeSeed t) else norm t)
      ([]++AFSelection.Actual.editedLayers es++post) c:=by
      cases hn:t.need <;> simpa [P2775Temporal.AFBridge.initial,hn] using g
    obtain ⟨n,hn,hlt⟩:=AFPhysical.full_af_deleted_center_improves vs ns va ha [] post es
      (by simpa using hr) h1 t p f off hb g' x hxA hx'
    exact ⟨n,hn,by omega⟩

theorem raw_cost_nonneg {t u:State} {rs:List Raw} {c:Int}
    (h:RawTrace t rs u c) : 0≤c := by
  induction h with
  | nil=>omega
  | @cons t r rs u n g tail ih=>
    have hv:=out_valid g
    unfold Valid at hv
    obtain ⟨ha,hl,hb⟩:=hv
    change 0≤(fee r.r r.p r.x:Int)+cut (P2775Temporal.AFBridge.out r.r t r.p r.x)+n
    unfold cut P2775Temporal.AFBridge.cut
    omega

theorem run_cost_nonneg {t:State} {rs:List Layer} {c:Int} (h:Run t rs c):0≤c := by
  induction h with
  | nil=>omega
  | @cons t r p x rs n g tail ih=>
    have hv:=out_valid g
    unfold Valid at hv
    obtain ⟨ha,hl,hb⟩:=hv
    change 0≤(fee r p x:Int)+cut (P2775Temporal.AFBridge.out r t p x)+n
    unfold cut P2775Temporal.AFBridge.cut
    omega

theorem prefix_index_protected {T:RootedTree} {s:Nat} {A:Holes}
    {rs:List Raw} {post:List Layer} (hr:rows T s A=rs.map Raw.r++post):
    1∉rs.tail.map (fun r=>r.r.idx) := by
  cases rs with
  | nil=>simp
  | cons r rs=>
    have h:Consecutive 1 (rows T s A):=by
      unfold Consecutive
      rw [row_indices]
      simp [rows]
    rw [hr] at h
    change Consecutive 1 (r.r::(rs.map Raw.r++post)) at h
    have ht:Consecutive 2 (rs.map Raw.r++post):=(consecutive_cons.mp h).2
    unfold Consecutive at ht
    intro hm
    change 1∈rs.map (fun r=>r.r.idx) at hm
    have hm':1∈(rs.map Raw.r++post).map Layer.idx:=by
      simp only [List.map_append,List.map_map,Function.comp_def]
      exact List.mem_append.mpr (.inl hm)
    rw [ht] at hm'
    have hh:=List.mem_range'_1.mp hm'
    omega

-- Every safe surviving token can be retired physically, as long as a
-- cheaper valid continuation consuming one fewer token is given. This
-- theorem is independent of how the continuation improvement is achieved.
theorem physical_replacement_improves {T:RootedTree} {s p f:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (t:EntryState) (off:ArithmeticOffer T s A t p)
    {u:State} {rs:List Raw} {post:List Layer} {a b:Int}
    (hrows:rows T s A=rs.map Raw.r++post)
    (h:RawTrace (P2775Temporal.AFBridge.initial t) rs u a)
    (desired:Bool) (hsafe:∃ v,SafeTrace true (P2775Temporal.AFBridge.initial t)
      (entrySafe t) rs u v a∧AFAge.present v desired)
    (better:Run (AFAge.reduce u desired) post b) (less:a+b<(f:Int)):
    ∃ n,SolvesWithin T ⟨s,A⟩ n ∧ n<p+f+T.dep s := by
  obtain ⟨v,hs,hv⟩:=hsafe
  have hb: t.b≤0:=(offer_flags off).1
  have vi:Valid (P2775Temporal.AFBridge.initial t):=by unfold P2775Temporal.AFBridge.initial;exact norm_valid _
  obtain ⟨start,ps,d,hret,geo,hstart,vstart,hle⟩:=
    retire_safe_trace hs vi (entry_safe_bound t hb).1 desired hv
  obtain ⟨es,hraw,hed,hparent⟩:=safe_edits geo (by simp) (prefix_index_protected hrows)
  have hrows':rows T s A=rawLayers es++post:=by rw [hraw];exact hrows
  have hh:=AFShort.rawTrace_append_run hret better
  rw [←hed] at hh
  have he:0≤d+b:=by have h1:=raw_cost_nonneg hret;have h2:=run_cost_nonneg better;omega
  let f':Nat:=(d+b).toNat
  have hcast:(f':Int)=d+b:=by dsimp [f'];omega
  have hlt:f'<f:=by omega
  rcases hstart with hst|⟨k,hk,hst⟩
  · rw [hst] at hh
    obtain ⟨n,hn,hcost⟩:=edited_complete_lift vs ns va ha es post hrows' hparent t p f' off
      ⟨d+b,by omega,hh⟩
    exact ⟨n,hn,by omega⟩
  · obtain ⟨p',off',hp'⟩:=refund_offer off k hk
    rw [hst,←refund_initial t k hk] at hh
    obtain ⟨n,hn,hcost⟩:=edited_complete_lift vs ns va ha es post hrows' hparent (refundState t k) p' f' off'
      ⟨d+b,by omega,hh⟩
    exact ⟨n,hn,by omega⟩

-- Cutwise old-safe age bound: protect at most two units total (virtual
-- entrance and first centre), subsequently add at most 3*weight births.
theorem inherited_safe_bound {t u:State} {rs:List Raw} {c:Int}
    (h:RawTrace t rs u c) (q:AFAge.Age) (hq:AFAge.ageValid q t)
    (hp:stock t-AFAge.ageTotal q≤2):
    stock u-AFAge.ageTotal (AFAge.ageFold rs q)≤2+3*(weight rs:Int):=by
  have hh:=AFAge.age_fold_birth_bound h q hq
  omega

theorem older_safe_exists {t u:State} {rs:List Raw} {c:Int}
    (h:RawTrace t rs u c) (q:AFAge.Age) (hq:AFAge.ageValid q t)
    (hp:stock t-AFAge.ageTotal q≤2) (large:2+3*(weight rs:Int)<stock u):
    ∃ k,AFAge.present (AFAge.ageFold rs q) k := by
  have hh:=inherited_safe_bound h q hq hp
  unfold AFAge.ageTotal at hh
  by_cases hl:0<(AFAge.ageFold rs q).l
  · exact ⟨true,hl⟩
  · exact ⟨false,by change 0<(AFAge.ageFold rs q).a;omega⟩

theorem older_safe_immediate {t u:State} {rs:List Raw} {c:Int}
    (h:RawTrace t rs u c) (q:AFAge.Age) (hq:AFAge.ageValid q t)
    (hp:stock t-AFAge.ageTotal q≤2) (large:2+3*(weight rs:Int)<u.a):
    AFAge.present (AFAge.ageFold rs q) false := by
  have hh:=inherited_safe_bound h q hq hp
  have hv:=AFAge.age_fold_valid h q hq
  unfold AFAge.ageValid at hv
  unfold AFAge.ageTotal stock at hh
  change 0<(AFAge.ageFold rs q).a
  omega

theorem older_safe_locked {t u:State} {rs:List Raw} {c:Int}
    (h:RawTrace t rs u c) (q:AFAge.Age) (hq:AFAge.ageValid q t)
    (hp:stock t-AFAge.ageTotal q≤2) (large:2+3*(weight rs:Int)<u.l):
    AFAge.present (AFAge.ageFold rs q) true := by
  have hh:=inherited_safe_bound h q hq hp
  have hv:=AFAge.age_fold_valid h q hq
  unfold AFAge.ageValid at hv
  unfold AFAge.ageTotal stock at hh
  change 0<(AFAge.ageFold rs q).l
  omega

-- General safe exchange: retain all original layer geometries and picks,
-- except for one missing release. The old stock token may have a different
-- endpoint type from the release; the endpoint explicitly records both.
theorem replace_safe_missing_release {t u:State} {rs tail:List Raw} {q:Raw} {c:Int}
    (h:RawTrace t (rs++q::tail) u c)
    (age:AFAge.Age) (hv:AFAge.ageValid age t)
    (hy:q.p.y<1+q.p.stop) (ht:q.r.terminal=false)
    (desired:Bool) (matchOld:AFAge.present (AFAge.ageFold (rs++q::tail) age) desired):
    ∃ k d,AFAge.present age k ∧
      RawTrace (AFAge.reduce t k) (rs++⟨q.r,AFAge.moreRelease q.p,q.x⟩::tail)
        (AFAge.add (AFAge.reduce u desired) (AFAge.typeFold tail true)) d ∧
      d≤c-(rs.length:Int)+1 := by
  obtain ⟨k,hk,hr⟩:=AFAge.old_removal_trace h age hv desired matchOld
  obtain ⟨mid,a,b,hfront,hback,hfee⟩:=AFSelection.Actual.raw_split hr
  cases hback with
  | @cons _ _ _ _ n g htail=>
    obtain ⟨gn,hred,hyfee⟩:=AFAge.release_plus g hy ht
    have he:AFAge.add (out q.r mid q.p q.x) true=out q.r mid (AFAge.moreRelease q.p) q.x:=
      (AFAge.add_inverse_reduce _ _ true hred).symm
    have hadd:=AFAge.add_trace htail true
    change RawTrace (AFAge.add (out q.r mid q.p q.x) true) tail
      (AFAge.add (AFAge.reduce u desired) (AFAge.typeFold tail true)) (n+tail.length) at hadd
    rw [he] at hadd
    have hcut:=AFAge.cut_added (out q.r mid q.p q.x) true
    rw [he] at hcut
    let q':Raw:=⟨q.r,AFAge.moreRelease q.p,q.x⟩
    have hback':RawTrace mid (q'::tail) (AFAge.add (AFAge.reduce u desired) (AFAge.typeFold tail true))
      ((fee q.r (AFAge.moreRelease q.p) q.x:Int)+cut (out q.r mid (AFAge.moreRelease q.p) q.x)+n+tail.length):=by
      have hh:=@RawTrace.cons mid q' tail _ (n+tail.length) gn hadd
      simpa [Int.add_assoc,AFSelection.Actual.cut,AFSelection.Actual.out,cut,out] using hh
    have hwhole:=AFShort.rawTrace_append hfront hback'
    refine ⟨k,_,hk,hwhole,?_⟩
    simp only [List.length_append,List.length_cons,Int.natCast_add,Int.natCast_succ] at hfee
    change c-((rs.length:Int)+(tail.length:Int)+1)=a+((fee q.r q.p q.x:Int)+cut (out q.r mid q.p q.x)+n) at hfee
    change cut (out q.r mid (AFAge.moreRelease q.p) q.x)=cut (out q.r mid q.p q.x)+1 at hcut
    change (fee q.r (AFAge.moreRelease q.p) q.x:Int)≤(fee q.r q.p q.x:Int)+1 at hyfee
    change a+((fee q.r (AFAge.moreRelease q.p) q.x:Int)+cut (out q.r mid (AFAge.moreRelease q.p) q.x)+n+tail.length)≤c-(rs.length:Int)+1
    omega

theorem typeFold_locked_no_park (rs:List Raw) (h:∀ q∈rs,q.p.stop=0):
    AFAge.typeFold rs true=true := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    have hr:=h r (by simp)
    have hs:=ih (fun q hm=>h q (by simp [hm]))
    simpa [AFAge.typeFold,AFAge.nextType,hr] using hs

theorem shifted_eq_add_reduce (t:State):AFAge.add (AFAge.reduce t false) true=shifted t 1:=rfl

-- In the low-immediate case there are many locked old tokens. If the
-- original route does not park after the omitted release, its new token
-- stays locked, so exact recovery is possible.
theorem missing_release_safe_locked {t u:State} {rs tail:List Raw} {q:Raw} {c:Int}
    (h:RawTrace t (rs++q::tail) u c) (age:AFAge.Age) (hv:AFAge.ageValid age t)
    (hp:stock t-AFAge.ageTotal age≤2)
    (hy:q.p.y<1+q.p.stop) (ht:q.r.terminal=false)
    (laterNone:∀ r∈tail,r.p.stop=0)
    (large:2+3*(weight (rs++q::tail):Int)<u.l):
    ∃ k d,AFAge.present age k ∧
      RawTrace (AFAge.reduce t k) (rs++⟨q.r,AFAge.moreRelease q.p,q.x⟩::tail) u d ∧
      d≤c-(rs.length:Int)+1 := by
  have hold:=older_safe_locked h age hv hp large
  obtain ⟨k,d,hk,hnew,hc⟩:=replace_safe_missing_release h age hv hy ht true hold
  rw [typeFold_locked_no_park tail laterNone,AFAge.add_reduce_cancel] at hnew
  exact ⟨k,d,hk,hnew,hc⟩

-- If the original route later parks, old safe survivor is immediate, as
-- is the newly released unit. The complete post-window state is exact.
theorem missing_release_safe_later_park {t u:State} {rs tail:List Raw} {q:Raw} {c:Int}
    (h:RawTrace t (rs++q::tail) u c) (age:AFAge.Age) (hv:AFAge.ageValid age t)
    (hp:stock t-AFAge.ageTotal age≤2)
    (hy:q.p.y<1+q.p.stop) (ht:q.r.terminal=false)
    (laterPark:∃ r∈tail,r.p.stop=1)
    (large:2+3*(weight (rs++q::tail):Int)<stock u):
    ∃ k d,AFAge.present age k ∧
      RawTrace (AFAge.reduce t k) (rs++⟨q.r,AFAge.moreRelease q.p,q.x⟩::tail) u d ∧
      d≤c-(rs.length:Int)+1 := by
  have hpark:∃ r∈(rs++q::tail),r.p.stop=1:=by
    obtain ⟨r,hm,hs⟩:=laterPark
    exact ⟨r,List.mem_append.mpr (.inr (List.mem_cons.mpr (.inr hm))),hs⟩
  have hlock:=AFAge.ageFold_zero_lock_after_park (rs++q::tail) age hpark
  obtain ⟨k,hk⟩:=older_safe_exists h age hv hp large
  have hold:AFAge.present (AFAge.ageFold (rs++q::tail) age) false:=by
    cases k
    · exact hk
    · change 0<(AFAge.ageFold (rs++q::tail) age).l at hk
      omega
  obtain ⟨k,d,hk,hnew,hc⟩:=replace_safe_missing_release h age hv hy ht false hold
  rw [AFAge.typeFold_false_after_park tail true laterPark,AFAge.add_reduce_cancel] at hnew
  exact ⟨k,d,hk,hnew,hc⟩

-- Complete greedy continuation at the next station after a missed release:
-- when a safe old immediate survivor is exchanged into a fresh lock, the
-- original station either unlocks it or spends one extra and actively parks.
theorem recover_shift_at_station {u:State} {r:Layer} {p:Pick} {x:Int}
    {rest:List Layer} {c:Int}
    (g:LegalAF r u p x) (tail:Run (out r u p x) rest c)
    (ha:3≤u.a) (hl:1≤u.l)
    (hc:1≤r.canStop) (ht:r.terminal=false)
    (hg:x=greedy r u p):
    ∃ d,Run (shifted u 1) (r::rest) d ∧
      d≤(fee r p x:Int)+cut (out r u p x)+c+4 := by
  have hbit:=g.bit
  by_cases hs:p.stop=1
  · have hu:=g.use
    have hv:=g.valid
    have hu':x≤2:=by omega
    have hb:balance r (shifted u 1) p x=balance r u p x:=rfl
    have gn:LegalAF r (shifted u 1) p x:=by
      refine ⟨?_,g.give,g.capacity,g.parking,g.bit,g.last,g.nonneg,?_,g.use,g.release⟩
      · change 0≤u.a-1 ∧ 0≤u.l+1 ∧ 0≤u.b
        exact ⟨by omega,by omega,hv.2.2⟩
      · change x≤u.a-1;omega
    have he:out r (shifted u 1) p x=out r u p x:=by
      apply AFStation.state_ext <;> simp only [out,P2775Temporal.AFBridge.out,hb] <;> simp [shifted,hs] <;> omega
    have htail:Run (out r (shifted u 1) p x) rest c:=by rw [he];exact tail
    refine ⟨_,.cons gn htail,?_⟩
    change (fee r p x:Int)+cut (out r (shifted u 1) p x)+c≤_
    rw [he];omega
  · have h0:p.stop=0:=by omega
    have hx:x=1:=by
      rw [hg]
      simp [greedy,h0]
      omega
    obtain ⟨gn,hd,hfee⟩:=active_park_missing g h0 hx ha hl hc ht
    have hv:=out_valid gn
    obtain ⟨d,hle,run⟩:=greedy_complete tail hv hd
    have hb:=dom_cut hd
    change cut (out r (shifted u 1) (extraPark p) 2)≤cut (out r u p x) at hb
    refine ⟨_,.cons gn (greedy_sound run),?_⟩
    change (fee r (extraPark p) 2:Int)+cut (out r (shifted u 1) (extraPark p) 2)+d≤_
    omega

end AFSaturation
#print axioms AFSaturation.active_park_missing
#print axioms AFSaturation.zero_lock_parked
#print axioms AFSaturation.zero_lock_active
#print axioms AFSaturation.zero_lock_missing
#print axioms AFSaturation.old_locked_exists

#print axioms AFSaturation.safe_step_valid
#print axioms AFSaturation.safe_step_loss
#print axioms AFSaturation.protected_surplus_remove
#print axioms AFSaturation.safe_remove_step

#print axioms AFSaturation.safe_geometry
#print axioms AFSaturation.safe_geometry_head
#print axioms AFSaturation.safe_trace_exists
#print axioms AFSaturation.safe_trace_bound
#print axioms AFSaturation.retire_safe_trace
#print axioms AFSaturation.entry_safe_bound
#print axioms AFSaturation.refund_initial
#print axioms AFSaturation.refund_offer
#print axioms AFSaturation.safe_edits
#print axioms AFSaturation.edited_complete_lift

#print axioms AFSaturation.raw_cost_nonneg
#print axioms AFSaturation.run_cost_nonneg
#print axioms AFSaturation.prefix_index_protected
#print axioms AFSaturation.physical_replacement_improves
#print axioms AFSaturation.inherited_safe_bound
#print axioms AFSaturation.older_safe_exists
#print axioms AFSaturation.older_safe_immediate
#print axioms AFSaturation.older_safe_locked
#print axioms AFSaturation.replace_safe_missing_release
#print axioms AFSaturation.typeFold_locked_no_park
#print axioms AFSaturation.shifted_eq_add_reduce
#print axioms AFSaturation.missing_release_safe_locked
#print axioms AFSaturation.missing_release_safe_later_park
#print axioms AFSaturation.recover_shift_at_station
