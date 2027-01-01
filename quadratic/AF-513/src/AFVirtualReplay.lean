import AFStationKernel
import AFAnchors
namespace AFVirtual
open P2775Temporal.Scan
open P2775Temporal.AFBridge
abbrev out := P2775Temporal.AFBridge.out
abbrev cut := P2775Temporal.AFBridge.cut

-- A temporary edited layer only allows dropping the original center.
-- All geometrical fields (side depths and parking) stay the same.
def editLayer (r:Layer) (keep:Bool):Layer := {r with realHole := r.realHole && keep}
def editPick (p:Pick) (m:Nat):Pick := {p with m:=m}
def count (r:Layer) (p:Pick):Int := (r.realHole.toNat:Int)+p.m
def removed (r:Layer) (p:Pick) (keep:Bool) (m:Nat):Int :=
  count r p - count (editLayer r keep) (editPick p m)

def Rel (old new:State) (pending:Int) : Prop :=
  Valid old ∧ Valid new ∧ old.a≤new.a ∧ old.a+old.l=new.a+new.l ∧
  old.b=new.b+pending ∧ 0≤pending

theorem payment_nonnegative (r:Layer) (p:Pick) (keep:Bool) (m:Nat) (hm:m≤p.m) :
    0≤removed r p keep m := by
  unfold removed count editLayer editPick
  cases r.realHole <;> cases keep <;> simp <;> omega

theorem balance_shift (r:Layer) (p:Pick) (keep:Bool) (m:Nat) (old new:State) (pending x:Int)
    (h:Rel old new pending) :
    balance (editLayer r keep) new (editPick p m) x =
    balance r old p x+pending-removed r p keep m := by
  obtain ⟨_,_,_,_,hb,_⟩:=h
  simp only [balance,removed,count,editLayer,editPick]
  omega

theorem edit_legal (r:Layer) (p:Pick) (keep:Bool) (m:Nat) (old new:State) (pending x:Int)
    (h:Rel old new pending) (hm:m≤p.m) (g:LegalAF r old p x) :
    LegalAF (editLayer r keep) new (editPick p m) x := by
  obtain ⟨_,hv,ha,_,_,_⟩:=h
  exact ⟨hv,g.give,by simpa [editPick,editLayer] using Nat.le_trans hm g.capacity,
    g.parking,g.bit,g.last,g.nonneg,Int.le_trans g.available ha,g.use,g.release⟩

theorem edited_step (r:Layer) (p:Pick) (keep:Bool) (m:Nat) (old new:State) (pending x:Int)
    (h:Rel old new pending) (hm:m≤p.m) (g:LegalAF r old p x)
    (hd:removed r p keep m≤pending)
    (hpos:removed r p keep m<pending → balance (editLayer r keep) new (editPick p m) x≤0) :
    let rem:=pending-removed r p keep m
    let o:=out r old p x
    let n:=out (editLayer r keep) new (editPick p m) x
    Rel o n rem ∧ cut o-cut n=rem := by
  have gn:=edit_legal r p keep m old new pending x h hm g
  have hs:=balance_shift r p keep m old new pending x h
  obtain ⟨ho,hn,ha,hk,hb,hpending⟩:=h
  let rem:=pending-removed r p keep m
  let o:=out r old p x
  let n:=out (editLayer r keep) new (editPick p m) x
  have hrem:0≤rem:=by dsimp [rem];omega
  have hbal : balance (editLayer r keep) new (editPick p m) x = balance r old p x+rem := by
    dsimp [rem];omega
  have hspl : max 0 (balance (editLayer r keep) new (editPick p m) x) =
      max 0 (balance r old p x) ∧
      max 0 (-(balance r old p x)) =
      max 0 (-(balance (editLayer r keep) new (editPick p m) x))+rem := by
    by_cases he:rem=0
    · rw [hbal,he,Int.add_zero]; simp
    · have hle:=hpos (by dsimp [rem] at he;omega)
      have hle':balance r old p x≤0:=by omega
      omega
  have hl:p.stop=0∨p.stop=1:=by have :=g.bit;omega
  have hvalid:Valid o∧Valid n:=⟨out_valid g,out_valid gn⟩
  have ha1:=AFStation.unlock_bridge r old p g.bit x
  have ha2:=AFStation.unlock_bridge (editLayer r keep) new (editPick p m) gn.bit x
  have hl1:=AFStation.lock_bridge r old p g.bit x
  have hl2:=AFStation.lock_bridge (editLayer r keep) new (editPick p m) gn.bit x
  change o.a = _ at ha1
  change n.a = new.a-x+(p.stop:Int)*new.l+max 0 (balance (editLayer r keep) new (editPick p m) x) at ha2
  change o.l=AFStation.lock old.l p.stop p.y at hl1
  change n.l=AFStation.lock new.l p.stop p.y at hl2
  have hb1:o.b=n.b+rem:=hspl.2
  rw [hspl.1] at ha2
  have hav:o.a≤n.a ∧ o.a+o.l=n.a+n.l ∧ o.b=n.b+rem := by
    rcases hl with hz|hz
    · simp [AFStation.lock,hz] at hl1 hl2
      have ha1':o.a=old.a-x+max 0 (balance r old p x):=by rw [ha1]; simp [hz]
      have ha2':n.a=new.a-x+max 0 (balance r old p x):=by rw [ha2]; simp [hz]
      omega
    · simp [AFStation.lock,hz] at hl1 hl2
      have ha1':o.a=old.a-x+old.l+max 0 (balance r old p x):=by rw [ha1]; simp [hz]
      have ha2':n.a=new.a-x+new.l+max 0 (balance r old p x):=by rw [ha2]; simp [hz]
      omega
  change Rel o n rem ∧ cut o-cut n=rem
  refine ⟨⟨hvalid.1,hvalid.2,hav.1,hav.2.1,hav.2.2,hrem⟩,?_⟩
  unfold cut P2775Temporal.AFBridge.cut
  omega

-- If all remaining deletions belong to the first v non-protected payments,
-- and at most 6 protected payments occur, positive debt cannot vanish early.
theorem positive_until_last (v done pending protect demand:Int)
    (hv:0≤v) (hp:0≤pending) (hprotect:0≤protect∧protect≤6)
    (hd:0≤demand) (hprefix:done+pending≤v) :
    0<32+v+demand-done-protect-pending := by omega

-- The protected side-white makes the old two-unit parking discount
-- remain present even after removing other side payments.
theorem discount_preserved (p:Pick) (m:Nat) (x:Int)
    (hm:m≤p.m)
    (hprotect:p.stop=1∧p.m>0∧x<2 → 0<m) :
    (p.stop=1 ∧ p.m>0 ∧ x<1+(p.stop:Int)) ↔
    ((editPick p m).stop=1 ∧ (editPick p m).m>0 ∧ x<1+((editPick p m).stop:Int)) := by
  simp only [editPick]
  constructor
  · intro h
    exact ⟨h.1,hprotect ⟨h.1,h.2.1,by rw [h.1] at h; omega⟩,h.2.2⟩
  · intro h
    exact ⟨h.1,by omega,h.2.2⟩

theorem fee_removed_side (r:Layer) (p:Pick) (keep:Bool) (m:Nat) (old new:State) (pending x c:Int)
    (h:Rel old new pending) (hm:m≤p.m) (g:LegalAF r old p x)
    (hprotect:p.stop=1∧p.m>0∧x<2 → 0<m) :
    (fee r p x:Int)-(fee (editLayer r keep) (editPick p m) x:Int) =
      (r.side.take p.m).sum-(r.side.take m).sum := by
  have gn:=edit_legal r p keep m old new pending x h hm g
  have hf:=AFStation.fee_bridge r old p x c g
  have hf':=AFStation.fee_bridge (editLayer r keep) new (editPick p m) x c gn
  let ofee:=fee r p x
  let nfee:=fee (editLayer r keep) (editPick p m) x
  change c+(ofee:Int)=_ at hf
  change c+(nfee:Int)=_ at hf'
  change (ofee:Int)-(nfee:Int)=_ 
  change c+(nfee:Int)=AFStation.costI c (r.side.take m).sum p.stop p.y x m at hf'
  simp only [AFStation.costI] at hf hf'
  have hd: ( (p.stop:Int)=1 ∧ 0<(p.m:Int) ∧ x<2) ↔ ((p.stop:Int)=1 ∧ 0<(m:Int) ∧ x<2) := by
    constructor
    · intro h; exact ⟨h.1,by exact_mod_cast hprotect ⟨by omega,by omega,h.2.2⟩,h.2.2⟩
    · intro h; exact ⟨h.1,by omega,h.2.2⟩
  simp only [hd] at hf
  omega


theorem edited_balance_positive (r:Layer) (p:Pick) (keep:Bool) (m:Nat)
    (old new:State) (pending x v done protect:Int)
    (h:Rel old new pending) (g:LegalAF r old p x)
    (hb:32+v-done-protect≤old.b)
    (hcount:done+count r p+pending-removed r p keep m≤v+6-protect) :
    balance (editLayer r keep) new (editPick p m) x ≤ -26 := by
  have he:=balance_shift r p keep m old new pending x h
  have hx:=g.use
  unfold count at hcount
  have hOld:balance r old p x=(r.realHole.toNat:Int)+p.m-1-p.stop+x-old.b:=rfl
  rw [hOld] at he
  omega

theorem edited_step_controlled (r:Layer) (p:Pick) (keep:Bool) (m:Nat) (old new:State)
    (pending x v done protect:Int)
    (h:Rel old new pending) (hm:m≤p.m) (g:LegalAF r old p x)
    (hd:removed r p keep m≤pending)
    (hb:32+v-done-protect≤old.b)
    (hcount:removed r p keep m<pending →
      done+count r p+pending-removed r p keep m≤v+6-protect) :
    let rem:=pending-removed r p keep m
    let o:=out r old p x
    let n:=out (editLayer r keep) new (editPick p m) x
    Rel o n rem ∧ cut o-cut n=rem :=
  edited_step r p keep m old new pending x h hm g hd (fun hp=>by
    have hn:=edited_balance_positive r p keep m old new pending x v done protect h g hb (hcount hp)
    omega)

-- A sorted selection of v original unprotected payments is a sublist
-- of the whole sorted six-window supply. Removing its j largest prices
-- saves at least the W(v)-W(v-j) used by Row::project.
theorem interval_pref_le {xs ys:List Int} (hs:xs.Sublist ys)
    (ho:ys.Pairwise (·≤·)) (start len:Nat) (h:start+len≤xs.length) :
    AFProject.pref ys (start+len)-AFProject.pref ys start ≤
      AFProject.pref xs (start+len)-AFProject.pref xs start := by
  induction len with
  | zero => simp
  | succ len ih =>
    have hlen:=hs.length_le
    have hx:start+len<xs.length:=by omega
    have hy:start+len<ys.length:=by omega
    have h1:=AFProject.pref_next xs (start+len) hx
    have h2:=AFProject.pref_next ys (start+len) hy
    have h3:=AFProject.sorted_sublist_get hs ho (start+len) hx
    have h4:=ih (by omega)
    rw [show start+(len+1)=start+len+1 by omega]
    omega

theorem largest_deleted_savings {xs W:List Int} (hs:xs.Sublist W) (ho:W.Pairwise (·≤·))
    (j:Nat) (h:j≤xs.length) :
    AFProject.pref W xs.length-AFProject.pref W (xs.length-j) ≤
      AFProject.pref xs xs.length-AFProject.pref xs (xs.length-j) := by
  have hh:=interval_pref_le hs ho (xs.length-j) j (by omega)
  rw [show xs.length-j+j=xs.length by omega] at hh
  exact hh

-- In a sorted side list, replacing any retained subset of exactly m
-- chosen side suppliers by its cheapest m preserves or improves fee.
theorem reselect_side_cheapest {ret side:List Int} (hs:ret.Sublist side)
    (ho:side.Pairwise (·≤·)) :
    AFProject.pref side ret.length ≤ AFProject.pref ret ret.length := by
  have hh:=interval_pref_le hs ho 0 ret.length (by omega)
  simpa [AFProject.pref_zero] using hh


structure Edit where
  r : Layer
  p : Pick
  x : Int
  keep : Bool
  m : Nat

def remCount (e:Edit):Int := removed e.r e.p e.keep e.m
def payCount (e:Edit):Int := count e.r e.p
def editValid (e:Edit):Prop :=
  e.m≤e.p.m ∧ (e.p.stop=1∧0<e.p.m∧e.x<2→0<e.m)

def remSum : List Edit→Int
  | []=>0
  | e::es=>remCount e+remSum es

def cutSaved : List Edit→Int
  | []=>0
  | _::es=>remSum es+cutSaved es

def verticalSaved : List Edit→Int
  | []=>0
  | e::es=>(e.r.side.take e.p.m).sum-(e.r.side.take e.m).sum+verticalSaved es

def control (v paid:Int) : List Edit→Prop
  | []=>True
  | e::es=>(0<remSum es→paid+payCount e+remSum es≤v+6) ∧
    control v (paid+payCount e) es

inductive Original : State→List Edit→State→Int→Prop
  | nil (t:State):Original t [] t 0
  | cons {t e es u n} :
    LegalAF e.r t e.p e.x →
    Original (out e.r t e.p e.x) es u n →
    Original t (e::es) u ((fee e.r e.p e.x:Int)+cut (out e.r t e.p e.x)+n)

inductive Edited : State→List Edit→State→Int→Prop
  | nil (t:State):Edited t [] t 0
  | cons {t e es u n} :
    LegalAF (editLayer e.r e.keep) t (editPick e.p e.m) e.x →
    Edited (out (editLayer e.r e.keep) t (editPick e.p e.m) e.x) es u n →
    Edited t (e::es) u ((fee (editLayer e.r e.keep) (editPick e.p e.m) e.x:Int)+
      cut (out (editLayer e.r e.keep) t (editPick e.p e.m) e.x)+n)

theorem remSum_nonnegative (es:List Edit) (he:∀ e∈es,editValid e) :
    0≤remSum es := by
  induction es with
  | nil => simp [remSum]
  | cons e es ih =>
    have hm:editValid e:=he e (by simp)
    have hh:=payment_nonnegative e.r e.p e.keep e.m hm.1
    have ht:=ih (fun e h=>he e (List.mem_cons_of_mem _ h))
    simp only [remSum,remCount];omega

theorem orig_out_lower (r:Layer) (t:State) (p:Pick) (x:Int) (g:LegalAF r t p x) :
    t.b-count r p ≤ (out r t p x).b := by
  have h:=g.use
  simp only [count,out,P2775Temporal.AFBridge.out,balance]
  omega

theorem replay_controlled {old u:State} {es:List Edit} {c:Int}
    (run:Original old es u c) (new:State) (v paid:Int)
    (h:Rel old new (remSum es))
    (hb:32+v-paid≤old.b)
    (he:∀ e∈es,editValid e) (hc:control v paid es) :
    ∃ w d, Edited new es w d ∧ Rel u w 0 ∧ c-d=cutSaved es+verticalSaved es := by
  induction run generalizing new paid with
  | nil old =>
    simp only [remSum] at h
    exact ⟨new,0,Edited.nil new,h,by simp [cutSaved,verticalSaved]⟩
  | @cons old e es u n g tail ih =>
    have hev:=he e (by simp)
    have het : ∀ e∈es,editValid e := fun e h=>he e (List.mem_cons_of_mem _ h)
    have hr:=remSum_nonnegative es het
    have hd:removed e.r e.p e.keep e.m≤remSum (e::es) := by
      simp only [remSum,remCount]; omega
    have hct:control v (paid+payCount e) es:=(hc.2)
    have hn:=edit_legal e.r e.p e.keep e.m old new (remSum (e::es)) e.x h hev.1 g
    have hcopy:=edited_step_controlled e.r e.p e.keep e.m old new (remSum (e::es))
      e.x v paid 0 h hev.1 g hd (by omega) (by
        intro hp
        have hpr:0<remSum es := by simp only [remSum,remCount] at hp;omega
        have hcx:=hc.1 hpr
        simp only [remSum,remCount,payCount] at hcx ⊢
        omega)
    have hrem:remSum (e::es)-removed e.r e.p e.keep e.m=remSum es:=by
      simp only [remSum,remCount]; omega
    rw [hrem] at hcopy
    have hbnext : 32+v-(paid+payCount e)≤(out e.r old e.p e.x).b := by
      have hh:=orig_out_lower e.r old e.p e.x g
      unfold payCount; omega
    obtain ⟨w,d,hed,hrf,hsave⟩:=ih (out (editLayer e.r e.keep) new (editPick e.p e.m) e.x)
      (paid+payCount e) hcopy.1 hbnext het hct
    have hfee:=fee_removed_side e.r e.p e.keep e.m old new (remSum (e::es)) e.x 0 h hev.1 g hev.2
    refine ⟨w,_,Edited.cons hn hed,hrf,?_⟩
    simp only [cutSaved,verticalSaved]
    have hcut:=hcopy.2
    omega

-- Horizontal accounting, with deletion volumes per successive layer.
def posBill (p:Int) : List Edit→Int
  | []=>0
  | e::es=>p*remCount e+posBill (p+1) es

theorem posBill_shift (es:List Edit) (p:Int) :
    posBill (p+1) es=posBill p es+remSum es := by
  induction es generalizing p with
  | nil => simp [posBill,remSum]
  | cons e es ih =>
    simp only [posBill,remSum]
    rw [ih (p+1),Int.add_mul]
    omega

theorem cutSaved_eq_position (es:List Edit) :
    cutSaved es=posBill 0 es := by
  induction es with
  | nil => simp [cutSaved,posBill]
  | cons e es ih =>
    simp only [cutSaved,posBill,Int.zero_mul,Int.zero_add]
    have hh:=posBill_shift es 0
    simp only [Int.zero_add] at hh
    omega

theorem posBill_offset (es:List Edit) (d:Int) :
    posBill d es=d*remSum es+posBill 0 es := by
  induction es generalizing d with
  | nil => simp [posBill,remSum]
  | cons e es ih =>
    simp only [posBill,remSum,Int.zero_mul,Int.zero_add]
    have hh:=posBill_shift es 0
    simp only [Int.zero_add] at hh
    rw [ih (d+1),hh,Int.mul_add,Int.add_mul]
    omega


theorem finished_replay (u w:State) (h:Rel u w 0) (hf:Finished u) :
    Finished w := by
  obtain ⟨hu,hw,ha,hk,hb,hp⟩:=h
  obtain ⟨h1,h2,h3⟩:=hf
  obtain ⟨ha',hl',hb'⟩:=hw
  exact ⟨by omega,by omega,by omega⟩

-- A complete replay gives the exact absolute saved sum (the d offset was
-- already charged on the preceding prefix). This is only an abstract
-- edited trace if keep=false; mandatory-center replacement still needs
-- the physical assignment proof.
theorem replay_absolute_saving {old u:State} {es:List Edit} {c:Int}
    (run:Original old es u c) (new:State) (v paid d:Int)
    (h:Rel old new (remSum es))
    (hb:32+v-paid≤old.b)
    (he:∀ e∈es,editValid e) (hc:control v paid es)
    (hf:Finished u) :
    ∃ w c', Edited new es w c' ∧ Finished w ∧
      c-c' + d*remSum es = posBill d es + verticalSaved es := by
  obtain ⟨w,c',h1,h2,h3⟩:=replay_controlled run new v paid h hb he hc
  refine ⟨w,c',h1,finished_replay u w h2 hf,?_⟩
  rw [cutSaved_eq_position] at h3
  rw [posBill_offset]
  omega

theorem comparison_implies_real_fee (oldPrefix newPrefix oldTail newTail oldVirt newVirt d j saved promised:Int)
  (hCmp:newVirt≤oldVirt)
  (hRecover:newPrefix-oldPrefix = newVirt-oldVirt-d*j+promised)
  (hDelete:oldTail-newTail+d*j=saved)
  (hSave:promised≤saved) :
  newPrefix+newTail≤oldPrefix+oldTail := by
  -- Recovery sign: real prefix already saved d*j, tail saves the rest.
  omega
end AFVirtual

#print axioms AFVirtual.payment_nonnegative
#print axioms AFVirtual.balance_shift
#print axioms AFVirtual.edit_legal
#print axioms AFVirtual.edited_step
#print axioms AFVirtual.positive_until_last
#print axioms AFVirtual.discount_preserved
#print axioms AFVirtual.fee_removed_side
#print axioms AFVirtual.edited_balance_positive
#print axioms AFVirtual.edited_step_controlled
#print axioms AFVirtual.interval_pref_le
#print axioms AFVirtual.largest_deleted_savings
#print axioms AFVirtual.reselect_side_cheapest
#print axioms AFVirtual.remSum_nonnegative
#print axioms AFVirtual.orig_out_lower
#print axioms AFVirtual.replay_controlled
#print axioms AFVirtual.posBill_shift
#print axioms AFVirtual.cutSaved_eq_position
#print axioms AFVirtual.posBill_offset
#print axioms AFVirtual.finished_replay
#print axioms AFVirtual.replay_absolute_saving
#print axioms AFVirtual.comparison_implies_real_fee

