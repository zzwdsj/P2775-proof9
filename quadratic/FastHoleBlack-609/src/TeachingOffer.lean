import TeachingRunBridge
namespace TeachingOffer
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan
open P2775Tree P2775Matching
open TeachingPrice TeachingBridge TeachingRunBridge

inductive Kind | direct | shallow | deepActual | deepVirtual
  deriving DecidableEq

structure Spec where
  kind:Kind
  d:Nat
  p:Nat
  D:Nat
  base:Nat
  A:List Nat
  L:List Nat

def realBranch (q:Spec):Prop:=q.kind=Kind.shallow∨q.kind=Kind.deepActual

def Shape (q:Spec):Prop:=
  (∀ w∈q.A,0<w) ∧ (∀ w∈q.L,0<w) ∧
  match q.kind with
  | .direct => q.d=0∧q.p=0∧q.D=0∧q.base=0∧q.A=[]
  | .shallow => q.d=0∧q.p=1∧q.D=1
  | .deepActual => 0<q.d∧0<q.p∧q.D=q.d+1
  | .deepVirtual => 0<q.d∧0<q.p∧q.D=q.d+1∧q.L=[]

def far (q:Spec) (J:Nat):Nat:=J-q.p
def immediate (q:Spec) (I J:Nat):Nat:=I-(q.p-J)
def locks (q:Spec) (J h:Nat):Nat:=far q J+h

structure Good (q:Spec) (I J h:Nat):Prop where
  shape:Shape q
  capA:I≤q.A.length
  capL:J≤q.L.length
  prep:q.p≤I+J
  branch:realBranch q→1≤J
  chain:h≤q.D
  full:0<far q J→h=q.D

def price (q:Spec) (I J h:Nat):Int:=
  (q.base:Int)+bill q.A I+bill q.L J+
    (q.d:Int)*((immediate q I J:Int)+far q J)+TeachingPrice.tri h

def seed (q:Spec) (I J h:Nat):Row:=
  ⟨(immediate q I J:Int)+locks q J h,locks q J h,0,price q I J h⟩

theorem bill_step_pos (xs:List Nat) (hpos:∀ w∈xs,0<w) (i:Nat) (cap:i<xs.length):
    (bill xs i:Int)+1≤bill xs (i+1):=by
  let ys:=nearest id xs
  have pm:ys.Perm xs:=nearest_perm _ _
  have hc:i<ys.length:=by rwa [pm.length_eq]
  have p:0<ys[i]:=hpos _ (pm.mem_iff.mp (List.getElem_mem hc))
  unfold bill
  change (weight id (ys.take i):Int)+1≤weight id (ys.take (i+1))
  rw [List.take_succ_eq_append_getElem hc,weight_append]
  simp [weight] at p ⊢
  omega

theorem bill_prev_pos (xs:List Nat) (hpos:∀ w∈xs,0<w) (j:Nat) (hp:0<j) (cap:j≤xs.length):
    (bill xs (j-1):Int)+1≤bill xs j:=by
  have g:=bill_step_pos xs hpos (j-1) (by omega)
  rwa [show j-1+1=j by omega] at g

theorem actual_p_pos {q:Spec} (s:Shape q) (r:realBranch q):0<q.p:=by
  unfold Shape at s
  unfold realBranch at r
  rcases r with eq|eq <;> (rw [eq] at s; simp at s; omega)

theorem non_direct_D_pos {q:Spec} (s:Shape q) (nd:q.kind≠Kind.direct):0<q.D:=by
  cases k:q.kind <;> simp [Shape,k] at s nd <;> omega

theorem good_cancel_far {q:Spec} {I J h:Nat} (g:Good q I J h) (z:0<far q J):
    Good q I (J-1) h:=by
  have jp:q.p<J:=by unfold far at z;omega
  refine ⟨g.shape,g.capA,by have:=g.capL;omega,by omega,?_,g.chain,?_⟩
  · intro rb
    have pp:=actual_p_pos g.shape rb
    omega
  · intro _
    exact g.full z

theorem good_cancel_chain {q:Spec} {I J h:Nat} (g:Good q I J h)
    (z:far q J=0) (hp:0<h):Good q I J (h-1):=
  ⟨g.shape,g.capA,g.capL,g.prep,g.branch,by have:=g.chain;omega,by omega⟩

theorem good_cancel_immediate {q:Spec} {I J h:Nat} (g:Good q I J h)
    (hp:0<immediate q I J):
    Good q (I-1) J h:=by
  have ip:I>q.p-J:=by unfold immediate at hp;omega
  exact ⟨g.shape,by have:=g.capA;omega,g.capL,by omega,g.branch,g.chain,g.full⟩

theorem immediate_cancel_far {q:Spec} {I J:Nat} (z:0<far q J):
    immediate q I (J-1)=immediate q I J ∧ far q (J-1)+1=far q J:=by
  unfold immediate far at *
  omega

theorem immediate_cancel_exact {q:Spec} {I J:Nat} (hp:0<immediate q I J):
    immediate q (I-1) J+1=immediate q I J:=by unfold immediate at *;omega

theorem price_cancel_far {q:Spec} {I J h:Nat} (g:Good q I J h) (z:0<far q J):
    price q I (J-1) h+1+(q.d:Int)≤price q I J h:=by
  have jp:0<J:=by unfold far at z;omega
  have bl:=bill_prev_pos q.L g.shape.2.1 J jp g.capL
  obtain ⟨a,b⟩:=immediate_cancel_far (I:=I) z
  have bc:(far q (J-1):Int)+1=far q J:=by omega
  have m:(q.d:Int)*((immediate q I (J-1):Int)+far q (J-1))+(q.d:Int)=
      (q.d:Int)*((immediate q I J:Int)+far q J):=by
    have e:((immediate q I (J-1):Int)+far q (J-1))+1=(immediate q I J:Int)+far q J:=by omega
    have f:=congrArg (fun x:Int=>(q.d:Int)*x) e
    simpa only [Int.mul_add,Int.mul_one] using f
  unfold price
  omega

theorem price_cancel_chain {q:Spec} {I J h:Nat} (hp:0<h):
    price q I J (h-1)+(h:Int)=price q I J h:=by
  have hh:(h-1:Nat)+1=h:=by omega
  have c:(↑(h-1:Nat):Int)+1=h:=by omega
  have e:=tri_diff (↑(h-1:Nat):Int)
  rw [c] at e
  unfold price
  omega

theorem price_cancel_immediate {q:Spec} {I J h:Nat} (g:Good q I J h)
    (hp:0<immediate q I J):
    price q (I-1) J h+1+(q.d:Int)≤price q I J h:=by
  have ip:0<I:=by unfold immediate at hp;omega
  have bl:=bill_prev_pos q.A g.shape.1 I ip g.capA
  have a:=immediate_cancel_exact hp
  have ac:(immediate q (I-1) J:Int)+1=immediate q I J:=by omega
  have m:(q.d:Int)*((immediate q (I-1) J:Int)+far q J)+(q.d:Int)=
      (q.d:Int)*((immediate q I J:Int)+far q J):=by
    have e:((immediate q (I-1) J:Int)+far q J)+1=(immediate q I J:Int)+far q J:=by omega
    have f:=congrArg (fun x:Int=>(q.d:Int)*x) e
    simpa only [Int.mul_add,Int.mul_one] using f
  unfold price
  omega

-- Exact legal initial quote with same preparation, one selected old
-- lock removed, no other source count or readiness changed.
theorem cancel_one_lock {q:Spec} {I J h:Nat} (g:Good q I J h)
    (pos:0<locks q J h):
    ∃ I' J' h', Good q I' J' h'∧
      immediate q I' J'=immediate q I J∧
      locks q J' h'+1=locks q J h∧
      price q I' J' h'+1≤price q I J h:=by
  by_cases z:far q J=0
  · have hp:0<h:=by unfold locks at pos;omega
    refine ⟨I,J,h-1,good_cancel_chain g z hp,rfl,?_,?_⟩
    · unfold locks;omega
    · have e:=price_cancel_chain (q:=q) (I:=I) (J:=J) hp
      omega
  · have p:0<far q J:=by omega
    have ⟨a,b⟩:=immediate_cancel_far (I:=I) p
    refine ⟨I,J-1,h,good_cancel_far g p,a,?_,?_⟩
    · unfold locks;omega
    · have e:=price_cancel_far g p
      omega

theorem low_lock_no_far {q:Spec} {I J h:Nat} (g:Good q I J h)
    (nd:q.kind≠Kind.direct) (low:locks q J h≤1):far q J=0:=by
  by_cases z:far q J=0
  · exact z
  · have h:=g.full (by omega)
    have d:=non_direct_D_pos g.shape nd
    unfold locks at low
    omega

theorem cancel_one_immediate {q:Spec} {I J h:Nat} (g:Good q I J h)
    (hp:0<immediate q I J):
    ∃ I',Good q I' J h∧immediate q I' J+1=immediate q I J∧
      price q I' J h+1≤price q I J h:=by
  exact ⟨I-1,good_cancel_immediate g hp,immediate_cancel_exact hp,by have t:=price_cancel_immediate g hp;omega⟩

#print axioms bill_step_pos
#print axioms good_cancel_far
#print axioms good_cancel_chain
#print axioms good_cancel_immediate
#print axioms price_cancel_far
#print axioms price_cancel_chain
#print axioms price_cancel_immediate
#print axioms cancel_one_lock
#print axioms low_lock_no_far
#print axioms cancel_one_immediate
end TeachingOffer
