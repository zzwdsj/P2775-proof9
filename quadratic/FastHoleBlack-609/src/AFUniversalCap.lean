import AFParameterConstructor
namespace AFUniversalCap
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

-- Only global parking count is necessary for cap. Arbitrary legal x, not
-- just greedy, can appear in a high-block or virtual physical certificate.
def Loose (s:BlackCap.State) (c:BlackCap.Choice) :=
  0≤c.h ∧ c.h≤1 ∧ 0≤c.m ∧ 0≤c.x ∧ c.x≤s.a ∧
  c.x≤1+c.park ∧ 0≤c.y ∧ c.y≤1+c.park
inductive LooseRun : BlackCap.State→List BlackCap.Choice→BlackCap.State→Prop
  | nil (s:BlackCap.State):LooseRun s [] s
  | cons {s t c cs}:Loose s c→LooseRun (c.next s) cs t→LooseRun s (c::cs) t

theorem loose_step {s c} (hs:BlackCap.Well s) (hc:Loose s c):
    BlackCap.Well (c.next s) ∧ (c.next s).k≤s.k+c.supply ∧
    (c.next s).b≤s.b+c.black+c.park := by
  obtain ⟨ha,hl,hb⟩:=hs
  obtain ⟨hh,hH,hm,hx,hX,hN,hy,hY⟩:=hc
  unfold BlackCap.Well BlackCap.Choice.next BlackCap.State.k BlackCap.Choice.supply BlackCap.Choice.debt BlackCap.Choice.black
  cases hz:c.z <;> simp [BlackCap.Choice.unlocked,BlackCap.Choice.park,hz] <;> omega

theorem loose_book {s t cs} (r:LooseRun s cs t) (hs:BlackCap.Well s):
    BlackCap.Well t ∧ 0≤BlackCap.black cs ∧ 0≤BlackCap.parks cs ∧ 0≤BlackCap.releases cs ∧
    BlackCap.releases cs≤BlackCap.supply cs ∧
    t.k-t.b=s.k-s.b+BlackCap.supply cs-BlackCap.black cs-BlackCap.parks cs ∧
    t.k≤s.k+BlackCap.supply cs ∧ t.b≤s.b+BlackCap.black cs+BlackCap.parks cs := by
  induction r with
  | nil s=>simp [BlackCap.supply,BlackCap.black,BlackCap.parks,BlackCap.releases,hs]
  | @cons s t c cs hc tail ih=>
    have ⟨hw,hsk,hsb⟩:=loose_step hs hc
    obtain ⟨ht,hB,hP,hR,hRS,hnet,hk,hb⟩:=ih hw
    have sn:=BlackCap.step_net s c
    obtain ⟨hh,hH,hm,hx,hX,hN,hy,hY⟩:=hc
    simp only [BlackCap.supply,BlackCap.black,BlackCap.parks,BlackCap.releases]
    refine ⟨ht,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals unfold BlackCap.Choice.black BlackCap.Choice.supply at *
    all_goals try omega
    cases hz:c.z <;> simp [BlackCap.Choice.park,hz] at * <;> omega

theorem global_count_cap {s u ps qs}
    (pre:LooseRun s ps u) (post:LooseRun u qs BlackCap.zero)
    (hs:BlackCap.Well s)
    (lock:2*(BlackCap.parks ps+BlackCap.parks qs)≤s.l+BlackCap.releases ps+BlackCap.releases qs) :
    u.k≤2*(BlackCap.black ps+BlackCap.black qs+s.b) ∧
    u.b≤2*(BlackCap.black ps+BlackCap.black qs+s.b) := by
  obtain ⟨hu,hBp,hPp,hRp,hSp,hnetp,hkp,hbp⟩:=loose_book pre hs
  obtain ⟨hz,hBq,hPq,hRq,hSq,hnetq,hkq,hbq⟩:=loose_book post hu
  have hks:s.l≤s.k:=by unfold BlackCap.State.k;have :=hs.1;omega
  change 0-0=u.k-u.b+BlackCap.supply qs-BlackCap.black qs-BlackCap.parks qs at hnetq
  omega

def choice (r:Layer) (p:Pick) (x:Int):BlackCap.Choice:=
  ⟨r.realHole.toNat,p.m,x,p.y,decide (p.stop=1)⟩
theorem choice_park {r s p x} (g:LegalAF r s p x):
    (choice r p x).park=(p.stop:Int) := by
  have bit:=g.bit
  by_cases hz:p.stop=1
  · simp [choice,BlackCap.Choice.park,hz]
  · have h:p.stop=0:=by omega
    simp [choice,BlackCap.Choice.park,h]

theorem choice_legal {r s p x} (g:LegalAF r s p x):
    Loose (BlackCapBridge.state s) (choice r p x) := by
  have hp:=choice_park g
  have hh:r.realHole.toNat≤1:=by cases r.realHole <;> decide
  have hx:=g.nonneg
  have ha:=g.available
  have hn:=g.use
  have hy:=g.release
  unfold Loose
  rw [hp]
  simp only [choice,BlackCapBridge.state]
  omega

theorem choice_next {r s p x} (g:LegalAF r s p x):
    (choice r p x).next (BlackCapBridge.state s)=BlackCapBridge.state (AFBridge.out r s p x) := by
  have hp:=choice_park g
  have hd:(choice r p x).debt (BlackCapBridge.state s)=-(balance r s p x):=by
    unfold BlackCap.Choice.debt
    rw [hp]
    simp only [choice,BlackCapBridge.state,balance]
    omega
  unfold BlackCap.Choice.next
  rw [hd]
  by_cases hz:p.stop=1 <;> simp [BlackCap.Choice.unlocked,BlackCapBridge.state,choice,AFBridge.out,hz,Int.add_comm]

inductive ActualTrace : AFBridge.State→List (Layer×Pick×Int)→Int→AFBridge.State→Prop
  | nil (s:AFBridge.State):ActualTrace s [] 0 s
  | cons {s r p x rs c t}:LegalAF r s p x→ActualTrace (AFBridge.out r s p x) rs c t→
    ActualTrace s ((r,p,x)::rs) ((fee r p x:Int)+AFBridge.cut (AFBridge.out r s p x)+c) t
def choices (rs:List (Layer×Pick×Int)):=rs.map fun (r,p,x)=>choice r p x

theorem actual_loose {s rs c t} (g:ActualTrace s rs c t):
    LooseRun (BlackCapBridge.state s) (choices rs) (BlackCapBridge.state t) := by
  induction g with
  | nil=>exact .nil _
  | cons legal tail ih=>
    apply LooseRun.cons (choice_legal legal)
    rw [choice_next legal]
    exact ih

#print axioms loose_book
#print axioms global_count_cap
#print axioms choice_legal
#print axioms choice_next
#print axioms actual_loose
end AFUniversalCap

