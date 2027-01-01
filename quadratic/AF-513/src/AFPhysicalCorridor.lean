import AFOrdinaryPhysical
namespace AFPhysicalCorridor
open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFPrice AFPricePhysical AFMainLocal AFOrdinaryPhysical AFKernelBridge
open AFOrdinaryShort
abbrev Label:=P2775Temporal.AFBridge.Label
def hs (rs:List Layer):=rs.map Layer.realHole
def H (rs:List Layer):Nat:=(AFKernels.countTrue (hs rs)).toNat
def chainFee (rs:List Layer) (v:Label):Int:=v.c+AFKernels.chainFee v.v.a v.v.b v.v.l (hs rs)
def tri (x:Int):Int:=x*(x+1)/2

theorem chain_fields (rs:List Layer) (v:Label) (h:Valid v.v) (Y:Nat):
    batchOut v.v (hs rs) Y =
      ⟨corridorA v rs.length (H rs),v.v.l+Y,corridorC v rs.length (H rs)⟩:=by
  have count:=(AFKernels.countTrue_bound (hs rs)).1
  have hH:(H rs:Int)=AFKernels.countTrue (hs rs):=Int.toNat_of_nonneg count
  have len:(hs rs).length=rs.length:=by simp [hs]
  unfold batchOut AFKernels.avail AFKernels.debt AFKernels.baseAvail AFKernels.signedDebt AFKernels.pos
  rw [len,←hH]
  unfold corridorA corridorB corridorC corridorD
  by_cases le:(rs.length:Int)≤v.v.a
  · rw [Int.min_eq_left le]
    rw [Int.max_eq_right (by omega:0≤v.v.a-(rs.length:Int)),Int.max_eq_left (by omega:(rs.length:Int)-v.v.a≤0)]
    congr 1 <;> congr 1 <;> try simp [corridorB,corridorD,Int.min_def,le] <;> omega
  · rw [Int.min_eq_right (by omega)]
    rw [Int.max_eq_left (by omega:v.v.a-(rs.length:Int)≤0),Int.max_eq_right (by omega:0≤(rs.length:Int)-v.v.a)]
    congr 1 <;> congr 1 <;> try simp [corridorB,corridorD,Int.min_def,le] <;> try omega
    congr 1 <;> omega

theorem tri_nat (y:Nat):tri (y:Int)=((y*(y+1)/2:Nat):Int):=by
  unfold tri
  push_cast
  omega

theorem chain_send_real {T:RootedTree} {s:Nat} {A:Holes} {pre rs:List Layer} {v:Label}
    (he:RealEntry T s A pre (asEntry v)) (hr:∀ r∈rs,Ordinary r) (y:Nat) (hy:y≤rs.length):
    RealEntry T s A (pre++rs) (asEntry ⟨⟨corridorA v rs.length (H rs),v.v.l+y,corridorC v rs.length (H rs)⟩,chainFee rs v+tri y⟩):=by
  have b:=chain_batch_real he hr y hy
  have hv:=real_entry_valid he
  change Valid v.v at hv
  rw [show (rs.map Layer.realHole)=hs rs from rfl,show (asEntry v).state=v.v from rfl,chain_fields rs v hv y] at b
  simpa [asEntry,chainFee,tri,batchCost,Int.add_assoc] using b
#print axioms chain_fields
#print axioms chain_send_real
theorem corridor_direct_real {T:RootedTree} {s:Nat} {A:Holes} {pre rs:List Layer} {v:Label}
    (he:RealEntry T s A pre (asEntry v)) (hr:∀ r∈rs,Ordinary r) (holes tasks:Nat) :
    ∀ w∈corridorDirectOne v rs.length (H rs) holes tasks (chainFee rs v),
      RealEntry T s A (pre++rs) (asEntry w):=by
  intro w hw
  unfold corridorDirectOne at hw
  dsimp only at hw
  split at hw
  · obtain ⟨y,hy,heq⟩:=List.mem_filterMap.mp hw
    have mem:=List.mem_range.mp hy
    have hy':y≤rs.length:=by omega
    split at heq
    · have eq:=Option.some.inj heq
      subst w
      rw [←tri_nat]
      exact chain_send_real he hr y hy'
    · contradiction
  · simp at hw

theorem release_curve_real {T:RootedTree} {s:Nat} {A:Holes} {pre rs:List Layer} {v:Label}
    (he:RealEntry T s A pre (asEntry v)) (hr:∀ r∈rs,Ordinary r) {holes tasks:Nat} {c:CurveRecord} {x:Int}
    (hc:releaseCurveOne v rs.length (H rs) holes tasks (chainFee rs v)=some c)
    (hf:0≤x-c.shift∧x-c.shift≤rs.length):
    RealEntry T s A (pre++rs) (asEntry (curveSend .release tri c x)):=by
  have hv:=real_entry_valid he
  change Valid v.v at hv
  have fields:=corridor_fields v rs.length (H rs) hv
  unfold releaseCurveOne at hc
  dsimp only at hc
  split at hc
  · have e:=Option.some.inj hc
    subst c
    dsimp only at hf
    let y:Nat:=(x-(corridorA v rs.length (H rs)+v.v.l)).toNat
    have ye:(y:Int)=x-(corridorA v rs.length (H rs)+v.v.l):=by omega
    have hy:y≤rs.length:=by omega
    have hs:=chain_send_real he hr y hy
    unfold curveSend
    dsimp only
    have hcast : ((corridorC v rs.length (H rs)).toNat:Int)=corridorC v rs.length (H rs):=Int.toNat_of_nonneg fields.2.2.2.2
    rw [hcast]
    have h1:x-corridorA v rs.length (H rs)=v.v.l+(y:Int):=by omega
    rw [h1,←ye]
    exact hs
  · contradiction
#print axioms corridor_direct_real
#print axioms release_curve_real
theorem H_len (rs:List Layer):H rs≤rs.length:=by
  have h:=AFKernels.countTrue_bound (hs rs)
  have hl:(hs rs).length=rs.length:=by simp [hs]
  unfold H
  omega

theorem corridor_after_real {T:RootedTree} {s:Nat} {A:Holes} {pre rs:List Layer}
    (fs:List Label) (holes tasks n P:Nat) (sel:SelectorRule)
    (all:inputCap n P fs) (hn:holes≤n) (ht:tasks≤n)
    (hr:∀ r∈rs,Ordinary r) (real:∀ v∈fs, RealEntry T s A pre (asEntry v)):
    ∀ w∈corridorAfter fs rs.length (H rs) holes tasks (chainFee rs) tri sel,
      RealEntry T s A (pre++rs) (asEntry w):=by
  intro w hw
  have hw':w∈corridorRaw fs rs.length (H rs) holes tasks (chainFee rs) tri sel:=compress_sound hw
  have facts:=release_curves_facts fs rs.length (H rs) holes tasks n P (chainFee rs) all (H_len rs) hn ht
  have cap:curveCap n (releaseCurves fs rs.length (H rs) holes tasks (chainFee rs)) :=
    fun c m=>⟨(facts c m).1,(facts c m).2.1⟩
  rcases List.mem_append.mp hw' with m|m
  · obtain ⟨v,vm,im⟩:=List.mem_flatMap.mp m
    exact corridor_direct_real (real v vm) hr holes tasks w im
  · obtain ⟨p,pm,rfl⟩:=List.mem_map.mp m
    obtain ⟨g,gm,src,eq,lo,hi,feas,feas',ta⟩:=
      batch_pick_facts n .release holes tasks rs.length _ cap sel p pm
    obtain ⟨v,vm,he⟩:=List.mem_filterMap.mp src
    have low:0≤p.row-p.curve.shift:=by
      have le:=Int.le_max_left 0 ((g.first.tag:Int)-5)
      dsimp [makeBatchGroup] at feas
      omega
    have upper:p.row-p.curve.shift≤rs.length:=by
      dsimp [makeBatchGroup] at feas'
      exact feas'
    exact release_curve_real (real v vm) hr he ⟨low,upper⟩
#print axioms corridor_after_real
end AFPhysicalCorridor
