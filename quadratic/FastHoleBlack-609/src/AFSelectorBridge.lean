import AFVirtualHandoff
import Selector
namespace AFSelectorBridge
open AFPrice AFVirtualPhysical
-- Actual indexed callback list for a fixed row. Maps only emitted calls.
def emitted (A:Audit.Matrix) (p:Round2.Priority) (n m i:Nat) (es:Nat→Entry) : List Entry :=
  ((Round2.selectFour A p n m).calls.filter (fun x=>x.1==i)).map (fun x=>es x.2)

theorem select_four_actual {A:Audit.Matrix} {n m i:Nat}
    (a:Audit.Monge A) (hn:0<n) (hm:0<m) (hi:i<n)
    (es:Nat→Entry) (score:Entry→Int)
    (eq:∀ j,m>j→A i j=score (es j)) :
    SelectFour ((List.range m).map es)
      (emitted A (fun j=>(es j).state.a) n m i es) score := by
  let p:Round2.Priority:=fun j=>(es j).state.a
  let t:=Round2.prepare A n m
  have h:Round2.TableSpec A n m t:=Round2.prepare_ok a hn hm
  have hsel:=Round2.select_ok a p hn hm
  obtain ⟨j,hj,hzero⟩:∃ j,j<m∧t.D i j=0 := (h.row i hi).1
  have hmin:A i j=t.lo i:=by
    change t.D i j=0 at hzero
    rw [h.diff] at hzero
    omega
  refine ⟨es j, List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,?_,?_⟩
  · intro e he
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp he
    have hu':u<m:=List.mem_range.mp hu
    have hnn:0≤t.D i u:=(h.row i hi).2 u hu'
    rw [h.diff] at hnn
    rw [←eq _ hj,←eq _ hu']
    omega
  · intro δ hδ
    obtain ⟨u,hu,hwin⟩:=hsel.cover i δ hi (by omega)
    have hum:u<m:=hwin.1
    refine ⟨es u,?_,List.mem_map.mpr ⟨u,List.mem_range.mpr hum,rfl⟩,?_,?_⟩
    · unfold emitted
      exact List.mem_map.mpr ⟨(i,u),List.mem_filter.mpr ⟨hu,by simp⟩,rfl⟩
    · have hcost:=hwin.2.1
      change A i u≤t.lo i+δ at hcost
      rw [←eq _ hum,←eq _ hj]
      omega
    · intro e he hc
      obtain ⟨v,hv,rfl⟩:=List.mem_map.mp he
      have hvm:v<m:=List.mem_range.mp hv
      have hab:A i v≤t.lo i+δ:=by
        rw [←eq _ hvm,←eq _ hj] at hc
        omega
      exact (hwin.2.2 v hvm hab).1
#print axioms select_four_actual
end AFSelectorBridge
