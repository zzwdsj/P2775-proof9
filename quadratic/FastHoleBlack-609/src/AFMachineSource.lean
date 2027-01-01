import AFMachineAudit
import AFTableSpace
import AFSegmentSpace
namespace AFMachineSource
open AFMachineAudit
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged

def labelSafe (n:Nat) (v:AFBridge.Label) : Prop :=
  Idx (key v.v) ((n:Int)+3) ∧ Idx v.v.b ((n:Int)+3) ∧
  I32 (key v.v) ∧ I32 v.v.a ∧ I32 v.v.l ∧ I32 v.v.b ∧
  Idx (key v.v*((n:Int)+3)+v.v.b) (((n:Int)+3)*((n:Int)+3)) ∧
  Idx ((n:Int)+key v.v-v.v.b) (2*(n:Int)+1) ∧
  Idx (AFBridge.slot v) 9 ∧ 0≤v.c ∧ v.c<1000000000 ∧ I32 v.c

theorem label_safe {n:Nat} {v:AFBridge.Label} (nmax:n≤1000)
    (h:Valid v.v ∧ key v.v≤(n:Int) ∧ v.v.b≤(n:Int))
    (cost:0≤v.c ∧ v.c≤48000000) : labelSafe n v := by
  have val:=h.1
  unfold Valid at val
  have k: key v.v=v.v.a+v.v.l:=rfl
  have h0:0≤(n:Int) ∧ (n:Int)≤1000 := by omega
  have hk:Idx (key v.v) ((n:Int)+3):=by unfold Idx;omega
  have hb:Idx v.v.b ((n:Int)+3):=by unfold Idx;omega
  have d:=directory_index n (key v.v) v.v.b h0 hk hb
  have t:=trim_index n (key v.v) v.v.b h0 (by omega) (by omega)
  have sl:=slot_bounds h.1
  unfold labelSafe I32 Idx at *
  omega

theorem source_kept_labels_safe {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (e:StageEvent) (em:e∈exactSourceEvents G s A L) (v:AFBridge.Label) (vm:v∈e.kept) :
    labelSafe T.vertices.length v := by
  have cap:=((exact_source_valid G vs ns va ha nmax L eq).2.2 e em).1 v vm
  have cost:=source_event_cost G vs ns va ha nmax L eq e em v vm
  have m:=layout_mass_1000 vs va nmax L eq
  have p:=prefix_weight_cap L m e.index
  unfold sourceCostLimit at cost
  exact label_safe nmax cap (by omega)

theorem source_final_labels_safe {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (v:AFBridge.Label) (vm:v∈exactSourceFinal G s A L) : labelSafe T.vertices.length v :=
  let facts:=source_final_cap_cost G vs ns va ha nmax L eq
  label_safe nmax (facts.1 v vm) (facts.2 v vm)

theorem source_kept_size_int {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (e:StageEvent) (em:e∈exactSourceEvents G s A L) :
    I32 e.kept.length ∧ I32 e.out.length ∧ (5*e.kept.length:Int)≤45270405 := by
  obtain ⟨a,b⟩:=source_event_space G vs ns va ha nmax L eq e em
  let n:Int:=T.vertices.length
  have nn:0≤n ∧ n≤1000:=by dsimp [n];omega
  have ac:(e.kept.length:Int)≤9*(n+3)*(n+3):=by
    have q:9*(T.vertices.length+1)*(T.vertices.length+1)≤9*(T.vertices.length+3)*(T.vertices.length+3):=Nat.mul_le_mul (Nat.mul_le_mul_left 9 (by omega)) (by omega)
    have m:=Nat.le_trans a q
    dsimp [n]
    exact_mod_cast m
  have bc:(e.out.length:Int)≤9*(n+3)*(n+3):=by
    have q:9*(T.vertices.length+1)*(T.vertices.length+1)≤9*(T.vertices.length+3)*(T.vertices.length+3):=Nat.mul_le_mul (Nat.mul_le_mul_left 9 (by omega)) (by omega)
    have m:=Nat.le_trans b q
    dsimp [n]
    exact_mod_cast m
  have e1:=packed_vector_count n e.kept.length (5*(e.kept.length:Int)) nn ⟨by omega,ac⟩ (by omega)
  have e2:=packed_vector_count n e.out.length 0 nn ⟨by omega,bc⟩ (by omega)
  exact ⟨e1.1,e2.1,e1.2.2⟩

#print axioms label_safe
#print axioms source_kept_labels_safe
#print axioms source_final_labels_safe
#print axioms source_kept_size_int
end AFMachineSource
