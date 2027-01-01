import AFComplete
namespace TeachingPrice
-- Exact row coordinates in LatestCompact.cpp / LatentSlot.cpp;
-- l here counts *real chosen* locked sources, not the implicit marker.
structure Row where
  x:Int
  l:Int
  b:Int
  c:Int
  deriving DecidableEq

def shift (v:Row) (k p:Int):Row:=⟨v.x+k,v.l+k,v.b,v.c+p⟩
def latest (v:Row):Row:=shift v 1 1
def undoLatest (v:Row):Row:=shift v (-1) (-1)
def whiteStep (v:Row) (black:Bool):Row:=
  let h:Int:=black.toNat
  let x:=v.x-h
  let b:=v.b+h
  ⟨x,v.l,b-(if x+b>v.l ∧ b>0 then 1 else 0),v.c+1+v.x+2*v.b⟩

def walk (v:Row) : List Bool→Row
  | []=>v
  | h::hs=>walk (whiteStep v h) hs

def tri (h:Int):Int:=h*(h+1)/2
def release (v:Row) (h:Nat):Row:=shift v h (tri h)
def corridor (v:Row) (hs:List Bool) (h:Nat):Row:=release (walk v hs) h

theorem shift_assoc (v:Row) (a b p q:Int):shift (shift v a p) b q=shift v (a+b) (p+q):=by
  cases v;simp [shift,Int.add_assoc]

theorem latest_inverse (v:Row):latest (undoLatest v)=v ∧ undoLatest (latest v)=v:=by
  cases v;simp [latest,undoLatest,shift];omega

theorem step_shift (v:Row) (k p:Int) (h:Bool):
    whiteStep (shift v k p) h=shift (whiteStep v h) k (p+k):=by
  have e:(v.x+k-(h.toNat:Int)+(v.b+(h.toNat:Int))>v.l+k ∧ v.b+(h.toNat:Int)>0) ↔
    (v.x-(h.toNat:Int)+(v.b+(h.toNat:Int))>v.l ∧ v.b+(h.toNat:Int)>0):=by omega
  simp only [whiteStep,shift,e]
  congr 1 <;> omega

theorem walk_shift (v:Row) (k p:Int) (hs:List Bool):
    walk (shift v k p) hs=shift (walk v hs) k (p+(hs.length:Int)*k):=by
  induction hs generalizing v p with
  | nil=>simp [walk]
  | cons h hs ih=>
    rw [walk,walk,step_shift,ih]
    have e: p+k+(hs.length:Int)*k=p+((h::hs).length:Int)*k:=by
      simp only [List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul];omega
    rw [e]

theorem walk_lock (v:Row) (hs:List Bool):(walk v hs).l=v.l:=by
  induction hs generalizing v with
  | nil=>rfl
  | cons h hs ih=>rw [walk,ih];rfl

theorem tri_diff (h:Int):tri (h+1)=tri h+h+1:=by
  unfold tri
  have e:(h+1)*(h+1+1)=h*(h+1)+2*(h+1):=by
    rw [show h+1+1=h+2 by omega,Int.mul_add,Int.mul_comm (h+1) h,Int.mul_comm (h+1) 2]
  rw [e]
  omega

theorem corridor_l (v:Row) (hs:List Bool) (h:Nat):(corridor v hs h).l=v.l+h:=by
  unfold corridor release shift
  rw [walk_lock]

theorem release_zero_pair (v:Row) (hs:List Bool):
    corridor v hs 1=latest (corridor v hs 0):=by
  unfold corridor release latest tri
  simp [shift]

-- The optional old depth-1 release can be decided after r real edges.
-- Its price1 at the previous station plus r horizontal units is exact.
theorem implicit_full_price (v:Row) (hs:List Bool):
    corridor (latest v) hs hs.length=corridor v hs (hs.length+1):=by
  unfold corridor latest
  rw [walk_shift]
  unfold release
  rw [shift_assoc]
  have h:=tri_diff (hs.length:Int)
  simp only [Int.natCast_succ,Int.mul_one]
  congr 1 <;> omega

-- Actual debit/carry comparisons are unchanged when one wholly locked
-- unit is removed/re-added. This is the local arithmetic exchange, not
-- a claim that arbitrary fixed-prefix states always admit that deletion.
theorem full_exchange_price (v:Row) (hs:List Bool) (h:Nat) (q:Int)
    (less:h<hs.length) (qpos:1≤q):
    let old:=corridor v hs h
    let newer:=corridor (shift v (-1) (-q)) hs (h+1)
    newer.x=old.x ∧ newer.l=old.l ∧ newer.b=old.b ∧
      newer.c=old.c-q-(hs.length:Int)+(h:Int)+1 ∧ newer.c+1≤old.c:=by
  unfold corridor
  rw [walk_shift]
  unfold release
  rw [shift_assoc]
  have th:=tri_diff (h:Int)
  simp only [Int.natCast_succ,Int.mul_neg_one,shift]
  rw [th]
  clear th
  have hl:(h:Int)+1≤hs.length:=by omega
  exact ⟨by omega,by omega,trivial,by omega,by omega⟩

def pickSide (v:Row) (i:Nat) (C:Int):Row:=⟨v.x+i,v.l,max 0 (v.b-i),v.c+C⟩
def park (v:Row) (i:Nat) (C:Int) (y:Nat):Row:=
  let w:=pickSide v i C
  let pay:Int:=if w.x+w.b>w.l then 1 else 0
  let rebate:Int:=if 0<i ∧ (v.x+v.b=v.l∨(i:Int)>v.b) then 1 else 0
  ⟨w.x-1+y,y,w.b+1-pay,w.c+3-2*rebate+y⟩

theorem side_latest (v:Row) (i:Nat) (C:Int):
  pickSide (latest v) i C=latest (pickSide v i C):=by
  simp [pickSide,latest,shift]
  congr 1 <;> omega

theorem side_lock (v:Row) (i:Nat) (C:Int):(pickSide v i C).l=v.l:=rfl
theorem park_latest (v:Row) (i:Nat) (C:Int):
    park v i C 1=latest (park v i C 0):=by
  simp [park,latest,shift,pickSide]

theorem park_lock (v:Row) (i:Nat) (C:Int) (y:Nat):(park v i C y).l=y:=rfl

def PairClosed (F:Row→Prop):Prop:=∀ v,v.l=0→(F v↔F (latest v))

-- Complete uncompressed reachable price-set across a real positive
-- corridor with strict saturation (old actual l>0 requires h=r).
def BatchImage (F:Row→Prop) (hs:List Bool) (w:Row):Prop:=
  ∃ (v:Row) (h:Nat), F v ∧ h≤hs.length ∧ (0<v.l→h=hs.length) ∧ corridor v hs h=w

theorem batch_pair_closed (F:Row→Prop) (hs:List Bool) (pos:0<hs.length)
    (valid:∀ v,F v→0≤v.l):PairClosed (BatchImage F hs):=by
  intro w wz
  constructor
  · rintro ⟨v,h,hv,cap,sat,eq⟩
    have vl:=valid v hv
    have l:=corridor_l v hs h
    rw [eq,wz] at l
    have hz:h=0:=by omega
    have vz:v.l=0:=by omega
    refine ⟨v,1,hv,by omega,by intro p;omega,?_⟩
    rw [release_zero_pair,←hz,eq]
  · rintro ⟨v,h,hv,cap,sat,eq⟩
    have vl:=valid v hv
    have l:=corridor_l v hs h
    rw [eq] at l
    change w.l+1=v.l+h at l
    have vz:v.l=0:=by
      by_cases zero:v.l=0
      · exact zero
      · have full:=sat (by omega)
        omega
    have ho:h=1:=by omega
    refine ⟨v,0,hv,by omega,by intro p;omega,?_⟩
    rw [ho,release_zero_pair] at eq
    have e:=congrArg undoLatest eq
    rw [(latest_inverse _).2,(latest_inverse _).2] at e
    exact e

-- Q is the true prefix list of possible side-white count/fee selections,
-- independent of whether the latest locked source is selected.
def StationImage (F:Row→Prop) (Q:Nat→Int→Prop) (w:Row):Prop:=
    (∃ v i C, F v ∧ Q i C ∧ pickSide v i C=w) ∨
    (∃ v i C y,F v ∧ Q i C ∧ 2≤v.l ∧ (y=0∨y=1) ∧ park v i C y=w)

theorem station_pair_closed (F:Row→Prop) (Q:Nat→Int→Prop) (closed:PairClosed F):
    PairClosed (StationImage F Q):=by
  intro w wz
  constructor
  · rintro (⟨v,i,C,hv,q,eq⟩|⟨v,i,C,y,hv,q,high,yy,eq⟩)
    · have vl:=side_lock v i C
      rw [eq,wz] at vl
      refine .inl ⟨latest v,i,C,(closed v vl.symm).mp hv,q,?_⟩
      rw [side_latest,eq]
    · have vl:=park_lock v i C y
      rw [eq,wz] at vl
      have zero:y=0:=by omega
      refine .inr ⟨v,i,C,1,hv,q,high,.inr rfl,?_⟩
      rw [park_latest,←zero,eq]
  · rintro (⟨v,i,C,hv,q,eq⟩|⟨v,i,C,y,hv,q,high,yy,eq⟩)
    · have vl:=side_lock v i C
      rw [eq] at vl
      change w.l+1=v.l at vl
      let p:=undoLatest v
      have p0:p.l=0:=by change v.l-1=0;omega
      have pv:latest p=v:=(latest_inverse v).1
      have hp:F p:=(closed p p0).mpr (pv.symm ▸ hv)
      refine .inl ⟨p,i,C,hp,q,?_⟩
      have e:=side_latest p i C
      rw [pv,eq] at e
      have x:=congrArg undoLatest e
      rw [(latest_inverse _).2,(latest_inverse _).2] at x
      exact x.symm
    · have vl:=park_lock v i C y
      rw [eq] at vl
      change w.l+1=(y:Int) at vl
      have one:y=1:=by omega
      refine .inr ⟨v,i,C,0,hv,q,high,.inl rfl,?_⟩
      rw [one,park_latest] at eq
      have e:=congrArg undoLatest eq
      rw [(latest_inverse _).2,(latest_inverse _).2] at e
      exact e

-- Every threshold is preserved with +1; this is equivalent to the
-- price equality F_1(x+1,b)=F_0(x,b)+1 including unreachable entries.
def AtMost (F:Row→Prop) (x l b B:Int):Prop:=∃ c≤B,F ⟨x,l,b,c⟩
theorem price_identity (F:Row→Prop) (closed:PairClosed F) (x b B:Int):
    AtMost F x 0 b B↔AtMost F (x+1) 1 b (B+1):=by
  constructor
  · rintro ⟨c,cb,h⟩
    refine ⟨c+1,by omega,?_⟩
    exact (closed ⟨x,0,b,c⟩ rfl).mp h
  · rintro ⟨c,cb,h⟩
    refine ⟨c-1,by omega,(closed ⟨x,0,b,c-1⟩ rfl).mpr ?_⟩
    unfold latest shift
    have e:c-1+1=c:=by omega
    simp [e]
    exact h

#print axioms step_shift
#print axioms walk_shift
#print axioms walk_lock
#print axioms tri_diff
#print axioms implicit_full_price
#print axioms full_exchange_price
#print axioms batch_pair_closed
#print axioms station_pair_closed
#print axioms price_identity
end TeachingPrice
