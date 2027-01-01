import AFHighVirtual
namespace AFRequestCover
open Rows
theorem terminal_requested (b:Block) (lo hi u:Int) (hpos:0<u)
    (hole:u≤b.holes b.R) (hh:u+(H b.f b.R:Int)≤hi):
    ∃ qs∈batches b lo hi,row b b.R u false∈qs:=by
  refine ⟨terminal b hi,by simp [batches],?_⟩
  unfold terminal
  apply List.mem_map.mpr
  refine ⟨u.toNat,?_ ,?_⟩
  · apply List.mem_range'.mpr
    refine ⟨u.toNat-1,by omega,by omega⟩
  · congr
    omega

theorem low_requested (b:Block) (lo hi u:Int) (i:Nat)
    (hip:0<i) (hiR:i<b.R) (hu:1≤u∧u≤32)
    (hh:(H b.f i:Int)+u≤hi)
    (hl:lo≤(H b.f i:Int)+u+(past b.f i).length):
    ∃ qs∈batches b lo hi,row b i u false∈qs:=by
  have uc:(u.toNat:Int)=u:=by omega
  refine ⟨low b lo hi u,?_,?_⟩
  · unfold batches
    apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    right
    apply List.mem_map.mpr
    refine ⟨u.toNat,?_ ,?_⟩
    · apply List.mem_range'.mpr
      refine ⟨u.toNat-1,by omega,by omega⟩
    · rw [uc]
  · unfold low
    apply List.mem_map.mpr
    refine ⟨i,?_ ,rfl⟩
    apply List.mem_filter.mpr
    refine ⟨?_,?_⟩
    · apply List.mem_range'.mpr
      exact ⟨i-1,by omega,by omega⟩
    · simp [lowTest,hh]
      omega

theorem colour_requested (b:Block) (lo hi:Int) (i v:Nat)
    (hip:0<i) (hiR:i<b.R) (hv:1≤v) (hcap:v≤(win b i).length)
    (hh:(H b.f i:Int)+32+v≤hi)
    (hl:lo≤(H b.f i:Int)+32+v+(past b.f i).length):
    ∃ qs∈batches b lo hi,row b i (32+v) true∈qs:=by
  let c:Nat:=(i-1)%6+1
  let j:Nat:=(i-1)/6
  have hc:1≤c∧c≤6:=by dsimp [c];omega
  have eq:i=c+j*6:=by dsimp [c,j];omega
  refine ⟨colour b lo hi c,?_,?_⟩
  · unfold batches
    apply List.mem_append.mpr
    right
    apply List.mem_map.mpr
    refine ⟨c,?_ ,rfl⟩
    apply List.mem_range'.mpr
    exact ⟨c-1,by omega,by omega⟩
  · unfold colour
    apply List.mem_flatMap.mpr
    refine ⟨i,?_ ,?_⟩
    · apply List.mem_range'.mpr
      refine ⟨j,by omega,?_⟩
      omega
    · apply chunk_mem.mpr
      refine ⟨v,?_ ,?_ ,rfl⟩
      · unfold firstV
        omega
      · unfold lastV
        omega

-- Sorted adjacent debts imply the exact first/last bounds used by segment.
theorem sorted_between {base:Bridge.Batch} (cols:Rows.Columns base)
    (j:Nat) (hj:j<base.m):
    (base.f 0).b≤(base.f j).b∧(base.f j).b≤(base.f (base.m-1)).b:=by
  have hm:0<base.m:=by omega
  have mono:∀ a b,a≤b→b<base.m→(base.f a).b≤(base.f b).b:=by
    intro a b hab hb
    induction b generalizing a with
    | zero=>
      have he:a=0:=by omega
      simp [he]
    | succ b ih=>
      by_cases he:a=b+1
      · simp [he]
      · exact Int.le_trans (ih a (by omega) (by omega)) (cols.sorted b hb)
  exact ⟨mono 0 j (by omega) hj,mono j (base.m-1) (by omega) (by omega)⟩

theorem request_covered (block:Block) (base:Bridge.Batch) (cols:Rows.Columns base)
    (j i:Nat) (hc:j<base.m) (hip:0<i) (hiR:i≤block.R) (u:Int)
    (hpos:0<u) (amount:0≤(base.f j).b-(H block.f i:Int)-u ∧
      (base.f j).b-(H block.f i:Int)-u≤(past block.f i).length)
    (hole:u≤block.holes i)
    (virt: i<block.R→32<u→u-32≤(win block i).length):
    ∃ qs∈calls block base, ∃ k:Nat,k<qs.length∧
      ((assemble base qs).ask k).i=i∧((assemble base qs).ask k).u=u∧
      ((assemble base qs).ask k).virt=(decide (i<block.R∧32<u))∧
      (assemble base qs).ask k=req (row block i u (decide (i<block.R∧32<u))):=by
  have bd:=sorted_between cols j hc
  let lo: Int:=(base.f 0).b
  let hi: Int:=(base.f (base.m-1)).b
  have hh:(H block.f i:Int)+u≤hi:=by dsimp [hi];omega
  have hl:lo≤(H block.f i:Int)+u+(past block.f i).length:=by dsimp [lo];omega
  have hm:∃ qs∈batches block lo hi,row block i u (decide (i<block.R∧32<u))∈qs:=by
    by_cases he:i=block.R
    · subst i
      simpa using terminal_requested block lo hi u hpos hole (by omega)
    · have hi':i<block.R:=by omega
      by_cases low:u≤32
      · simpa [show ¬32<u by omega] using low_requested block lo hi u i hip hi' ⟨by omega,low⟩ hh hl
      · let v:Nat:=(u-32).toNat
        have eq:u=32+v:=by dsimp [v];omega
        have hcap:v≤(win block i).length:=by have h:=virt hi' (by omega);dsimp [v];omega
        have hq:=colour_requested block lo hi i v hip hi' (by dsimp [v];omega) hcap (by omega) (by omega)
        rw [←eq] at hq
        simpa [hi',show 32<u by omega] using hq
  obtain ⟨qs,hqs,hq⟩:=hm
  obtain ⟨k,hk,he⟩:=List.mem_iff_getElem.mp hq
  refine ⟨qs,hqs,k,hk,?_⟩
  rw [ask_eq base hk,he]
  simp [req,row]
#print axioms terminal_requested
#print axioms low_requested
#print axioms colour_requested
#print axioms sorted_between
#print axioms request_covered
end AFRequestCover
