import PackedRows
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

def stationLoops (r : Layer) (rs : List Layer) (t : EntryState) (p : Pick) :=
  let available := ((rs.map holes).sum:Int)-(t.need.toNat-p.give:Nat)
  let T := ((rs.map targets).sum:Int)
  let K := ((t.a+t.l-p.x+p.y:Nat):Int)
  let b0 := t.b+own r t p-1-p.stop+p.x
  p.give≤t.need.toNat ∧ 0≤available ∧ p.stop≤r.canStop ∧ p.x≤min t.a (1+p.stop) ∧
    p.y≤1+p.stop ∧ K≤T ∧ max 0 (-available-b0)≤(p.m:Int) ∧
    (p.m:Int)≤min ((r.side.length:Int)-ds r p) (T-K-b0)

theorem station_loops (inner : r.terminal=false) (bit : r.canStop≤1) :
    stationLoops r rs t p ↔ Legal r t p ∧ Fits rs (out r t p) := by
  have raw : (out r t p).b=t.b+own r t p+p.m-1-p.stop+p.x := rfl
  have facts (g : Legal r t p) :
      (out r t p).a+(out r t p).l=t.a+t.l-p.x+p.y ∧
      (out r t p).need.toNat=t.need.toNat-p.give := by
    have := g.balance
    have := g.available
    omega
  unfold stationLoops Fits right left
  constructor
  · intro h
    have l : Legal r t p :=
      ⟨h.1,by omega,h.2.2.1,by omega,by simp [inner],by omega,by omega,by omega⟩
    obtain ⟨a,b⟩ := facts l
    rw [a,b,raw]
    exact ⟨l,by omega,by omega⟩
  · rintro ⟨g,h,j⟩
    obtain ⟨a,b⟩ := facts g
    have := g.debit
    have := g.parking
    have := g.available
    have := g.use
    have := g.release
    have := g.capacity
    rw [a,raw] at h
    rw [b,raw] at j
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
#print axioms station_loops

variable {I : Prices} {B : Nat}

def stationStream (I : Prices) (B : Nat) (r : Layer) (rs : List Layer) : Prices :=
  fun u v => ∃ t c p, I t c ∧ stationLoops r rs t p ∧ out r t p=u ∧
    Under B (c+localFee r p+lower rs u) ∧ v=c+localFee r p+cut u

theorem station_stream (inner : r.terminal=false) (bit : r.canStop≤1) :
    stationStream I B r rs=screened rs B (nextPrice I r) := by
  funext u v
  apply propext
  constructor
  · rintro ⟨t,c,p,h,l,rfl,ok,rfl⟩
    obtain ⟨g,fit⟩ := (station_loops inner bit).mp l
    exact ⟨⟨_,_,_,h,g,rfl,rfl⟩,fit,by rw [save_fee]; exact ok⟩
  · rintro ⟨⟨t,c,p,h,g,rfl,rfl⟩,fit,ok⟩
    rw [save_fee] at ok
    exact ⟨_,_,_,h,(station_loops inner bit).mpr ⟨g,fit⟩,rfl,ok,rfl⟩
#print axioms station_stream

theorem station_key (inner : r.terminal=false) (bit : r.canStop≤1)
    {k : Nat} {b : Int} {h : Bool} {H : List Label}
    (row : rowOf (stationStream I B r rs) k b h H)
    (bound : ∀ x∈H, x.2≤infCost) :
    let u := labelState k b h (0,0)
    Generated (fun t c => I t c ∧ allowedKey rs B u) r (keyCap rs B u) k b h H := by
  rw [station_stream inner bit] at row
  exact station_generated row bound
#print axioms station_key

theorem end_iff (last : r.terminal=true) :
    Can I [r] n ↔ ∃ t c m, I t c ∧ Finish r t m ∧ c+m≤n := by
  simp only [Can,finish_iff last]
#print axioms end_iff

end Scan
end P2775Temporal
