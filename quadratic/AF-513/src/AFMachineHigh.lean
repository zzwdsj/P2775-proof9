import AFMachineSource
import AFSourceBatchLayout
namespace AFMachineHigh
open AFMachineAudit
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged

theorem prefix_uniform {r:Rows.Row} (h:Rows.Good r):
    (∀ t:Int,0≤t→t≤(Rows.req r).g→ -2000000≤(Rows.req r).G t ∧ (Rows.req r).G t≤2000000) ∧
    (∀ t:Int,0≤t→t≤(Rows.req r).w→ -2000000≤(Rows.req r).W t ∧ (Rows.req r).W t≤2000000) ∧
    (∀ t:Int,0≤t→t≤((Rows.req r).g+(Rows.req r).w:Nat)→ -4000000≤(Rows.req r).U t ∧ (Rows.req r).U t≤4000000) := by
  have rep:=Rows.represents h
  constructor
  · intro t lo hi
    change t≤(r.past.length:Int) at hi
    have a:=rep.1 t.toNat (by omega)
    rw [Int.toNat_of_nonneg lo] at a
    rw [a]
    have p:=Rows.prefix_bound h.old t.toNat (by omega)
    have q:=h.old.size
    omega
  constructor
  · intro t lo hi
    change t≤(r.next.length:Int) at hi
    have a:=rep.2 t.toNat (by omega)
    rw [Int.toNat_of_nonneg lo] at a
    rw [a]
    have p:=Rows.prefix_bound h.new t.toNat (by omega)
    have q:=h.new.size
    omega
  · intro t lo hi
    change t≤((r.past.length+r.next.length:Nat):Int) at hi
    obtain ⟨p,_,cut,eq⟩ := (Rows.finished h.old.sorted h.new.sorted r.origin).2.2.2.2 t.toNat (by omega)
    have p1:=Rows.prefix_bound h.old _ cut.old
    have p2:=Rows.prefix_bound h.new _ cut.new
    have a:=h.old.size
    have b:=h.new.size
    have x:=cut.old
    have y:=cut.new
    change -4000000≤(Rows.build r.past r.next r.origin).U t.toNat ∧ (Rows.build r.past r.next r.origin).U t.toNat≤4000000
    omega

theorem price_interval (P:Int→Int) (g:Nat) (t:Int)
    (hg:g≤2000) (ht:-8000≤t ∧ t≤8000)
    (p:∀ z,0≤z→z≤(g:Int)→ -4000000≤P z ∧ P z≤4000000):
    -4000000≤Bridge.price P g t ∧ Bridge.price P g t≤11000000000000000 := by
  let z:=Round2.clip 0 (g:Int) t
  have zr:0≤z ∧ z≤g:=by unfold z Round2.clip;omega
  have x:=p z zr.1 zr.2
  have d:0≤max (z-t) (t-z) ∧ max (z-t) (t-z)≤10000:=by omega
  change -4000000≤P z+1099511627776*max (z-t) (t-z) ∧ P z+1099511627776*max (z-t) (t-z)≤11000000000000000
  omega

theorem value_interval {r:Rows.Row} (h:Rows.Good r)
    (H:0≤r.H ∧ r.H≤1000) (hu:r.u≤1032) (x:Bridge.State)
    (b:0≤x.b ∧ x.b≤1000) (c:0≤x.c ∧ x.c≤48000000):
    -100000000≤Bridge.value (Rows.req r) x ∧
      Bridge.value (Rows.req r) x≤14000000000000000 ∧
      I64 (Bridge.value (Rows.req r) x) := by
  have uniform:=prefix_uniform h
  have gg:(Rows.req r).g=r.past.length:=rfl
  have ww:(Rows.req r).w=r.next.length:=rfl
  have g:=h.old.size
  have w:=h.new.size
  have qp:=Rows.quota h
  have vg:Bridge.v (Rows.req r)≤(Rows.req r).w:=qp.2
  have vx: Bridge.s (Rows.req r) x=x.b-r.H-32:=rfl
  have hh:0<(Rows.req r).u:=h.pos
  have ueq:(Rows.req r).u=r.u:=rfl
  have H_eq:(Rows.req r).H=r.H:=rfl
  have pG:∀ z,0≤z→z≤((Rows.req r).g:Int)→-4000000≤(Rows.req r).G z ∧ (Rows.req r).G z≤4000000:=by
    intro z a b
    have f:=uniform.1 z a b
    omega
  have pU:∀ z,0≤z→z≤(((Rows.req r).g+(Rows.req r).w:Nat):Int)→-4000000≤(Rows.req r).U z ∧ (Rows.req r).U z≤4000000:=uniform.2.2
  have wr:=uniform.2.1 (Bridge.v (Rows.req r)) (by omega) (by omega)
  have a:=price_interval (Rows.req r).G (Rows.req r).g (Bridge.s (Rows.req r) x-Bridge.v (Rows.req r)) (by omega) (by omega) pG
  have d:=price_interval (Rows.req r).U ((Rows.req r).g+(Rows.req r).w) (Bridge.s (Rows.req r) x) (by omega) (by omega) pU
  have f:=price_interval (Rows.req r).G (Rows.req r).g (x.b-(Rows.req r).H-(Rows.req r).u) (by omega) (by omega) pG
  change -100000000≤Bridge.value (Rows.req r) x ∧ Bridge.value (Rows.req r) x≤14000000000000000 ∧ I64 (Bridge.value (Rows.req r) x)
  unfold Bridge.value Bridge.splitAt
  split
  · split <;> dsimp only <;> unfold I64 <;> omega
  · dsimp only; unfold I64;omega

theorem row_u_from_calls (b:Rows.Block) (base:Bridge.Batch)
    (hi:(base.f (base.m-1)).b≤1000) (rs:List Rows.Row) (rm:rs∈Rows.calls b base)
    (r:Rows.Row) (m:r∈rs) :
    r.u≤1032 := by
  change rs∈Rows.batches b (base.f 0).b (base.f (base.m-1)).b at rm
  simp only [Rows.batches,List.mem_append,List.mem_singleton,List.mem_map] at rm
  rcases rm with (rfl|⟨u,um,rfl⟩)|⟨c,cm,rfl⟩
  · unfold Rows.terminal at m
    obtain ⟨u,um,rfl⟩:=List.mem_map.mp m
    obtain ⟨j,jm,e⟩:=List.mem_range'.mp um
    change (u:Int)≤1032
    have z:Int.toNat (min (b.holes b.R) ((base.f (base.m-1)).b-Rows.H b.f b.R))≤1000 := by omega
    omega
  · unfold Rows.low at m
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp m
    obtain ⟨j,jm,e⟩:=List.mem_range'.mp um
    change (u:Int)≤1032
    omega
  · unfold Rows.colour at m
    obtain ⟨i,im,m⟩:=List.mem_flatMap.mp m
    obtain ⟨v,vl,vh,rfl⟩:=(Rows.chunk_mem (b:=b)).mp m
    unfold Rows.lastV at vh
    change 32+(v:Int)≤1032
    omega

theorem actual_row_H (b:Rows.Block) (base:Bridge.Batch) (a:Rows.Local b) (rp:0<b.R)
    (rs:List Rows.Row) (rm:rs∈Rows.calls b base) (r:Rows.Row) (m:r∈rs) :
    0≤r.H ∧ r.H≤1000 := by
  have h:=call_row_shape b base rs rp rm r m
  have j:r.i≤b.N:=by have:=a.end_le;omega
  have hi:=Rows.mass_mono b.f j
  have cap:=a.size
  unfold Rows.mass at hi cap
  have e:r.H=(Rows.H b.f r.i:Int):=congrArg Rows.Row.H h.2.2
  rw [e]
  omega

#print axioms prefix_uniform
#print axioms price_interval
#print axioms value_interval
#print axioms row_u_from_calls
#print axioms actual_row_H
end AFMachineHigh
