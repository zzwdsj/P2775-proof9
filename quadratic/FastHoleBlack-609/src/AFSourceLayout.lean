import AFHighDispatch
import StationRows
namespace AFSourceLayout
open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFPrice AFPricePhysical AFMain AFProgress AFZeroSmall

structure Layout where
  leading:List Layer
  units:List LayerUnit
  terminal:Layer
  leadPlain:∀ r∈leading,AFZeroSmall.Plain r
  unitsReal:∀ u∈units,u.real
  terminalTrue:terminal.terminal=true
  terminalStop:terminal.canStop=0

def Layout.leadBlocks (L:Layout):List (List Layer):=
  match L.leading with
  | []=>[]
  | r::rs=>[r::rs]
def Layout.offset (L:Layout):Nat:=L.leadBlocks.length
def Layout.blocks (L:Layout):List (List Layer):=
  L.leadBlocks++L.units.map LayerUnit.rows++[[L.terminal]]
def Layout.prefix (L:Layout) (i:Nat):List Layer:=(L.blocks.take i).flatten
def Layout.suffix (L:Layout) (i:Nat):List Layer:=(L.blocks.drop i).flatten
def Layout.rows (L:Layout):List Layer:=L.blocks.flatten

theorem lead_flat (L:Layout):L.leadBlocks.flatten=L.leading:=by
  unfold Layout.leadBlocks
  cases L.leading <;> simp

theorem rows_eq (L:Layout):L.rows=L.leading++layerRows L.units++[L.terminal]:=by
  unfold Layout.rows Layout.blocks
  simp [layerRows,lead_flat,List.flatten_append]

theorem block_nonempty (L:Layout):∀ x∈L.blocks,0<x.length:=by
  intro x hx
  simp only [Layout.blocks,List.mem_append,List.mem_map,List.mem_singleton] at hx
  rcases hx with (lead|⟨u,_,rfl⟩)|rfl
  · unfold Layout.leadBlocks at lead
    cases he:L.leading with
    | nil=>simp [he] at lead
    | cons r rs=>
      simp [he] at lead
      subst x
      simp
  · simp [LayerUnit.rows]
  · simp

theorem prefix_split (L:Layout) (i:Nat):L.prefix i++L.suffix i=L.rows:=by
  unfold Layout.prefix Layout.suffix Layout.rows
  rw [←List.flatten_append,List.take_append_drop]

def Layout.cuts (L:Layout):Cuts where
  count:=L.blocks.length
  pos:=fun i=>(L.prefix i).length
  rows:=L.rows
  zero:=rfl
  last:=by simp [Layout.prefix,Layout.rows]
  le:=by intro i hi;have h:=congrArg List.length (prefix_split L i);simp at h;omega
  inc:=by
    intro i hi
    have h:=List.take_succ_eq_append_getElem hi
    change (L.prefix i).length<(L.prefix (i+1)).length
    unfold Layout.prefix
    rw [h,List.flatten_append]
    have hb:=block_nonempty L L.blocks[i] (List.getElem_mem hi)
    simp
    omega

theorem cut_pre (L:Layout) (i:Nat):L.cuts.pre i=L.prefix i:=by
  change L.rows.take (L.prefix i).length=L.prefix i
  rw [←prefix_split L i]
  simp
theorem cut_post (L:Layout) (i:Nat):L.cuts.post i=L.suffix i:=by
  change L.rows.drop (L.prefix i).length=L.suffix i
  rw [←prefix_split L i]
  simp

theorem site_count (L:Layout):L.cuts.count=L.offset+L.units.length+1:=by
  simp [Layout.cuts,Layout.blocks,Layout.offset,Nat.add_assoc]

theorem site_prefix (L:Layout) (j:Nat) (hj:j≤L.units.length):
    L.cuts.pre (L.offset+j)=beforeAt L.leading L.units j:=by
  rw [cut_pre]
  unfold Layout.prefix Layout.blocks Layout.offset beforeAt
  simp only [List.append_assoc]
  rw [List.take_append, List.take_append_of_le_length (by simp;omega),List.flatten_append,lead_flat,←List.map_take]
  rfl

theorem site_post (L:Layout) (j:Nat) (hj:j≤L.units.length):
    L.cuts.post (L.offset+j)=afterAt L.units L.terminal j:=by
  rw [cut_post]
  unfold Layout.suffix Layout.blocks Layout.offset afterAt
  simp only [List.append_assoc]
  rw [List.drop_append,List.drop_append_of_le_length (by simp;omega),List.flatten_append,←List.map_drop]
  rfl

def Layout.station (L:Layout) (i:Nat):Prop:=
  L.offset≤i∧i-L.offset<L.units.length
instance (L:Layout) (i:Nat):Decidable (L.station i):=inferInstanceAs (Decidable (_∧_))

def Layout.policy (L:Layout) (n:Nat) (first:Nat→Int→Bool):Policy where
  threshold:=fun i=>thresholdAt n L.units (i-L.offset)
  blockFirst:=fun i k=>first (i-L.offset) k
  window:=fun i=>layerRows ((L.units.drop (i-L.offset)).take 6)
  position:=fun i=>(L.prefix i).length+1

def Layout.normalizeAt (L:Layout) (i:Nat) (xs:List Entry):List Entry :=
  if L.station i∧L.offset<i then AFMainLocal.trim (AFMainLocal.directory xs) else xs

theorem layout_norm_real {T:RootedTree} {s:Nat} {A:Holes} (L:Layout)
    {i:Nat} {xs:List Entry} (h:∀ e∈xs,Real T s A L.cuts (i,e)):
    ∀ e∈L.normalizeAt i xs,Real T s A L.cuts (i,e):=by
  intro e he
  unfold Layout.normalizeAt at he
  split at he
  · exact h e (AFMainLocal.directory_in (List.mem_filter.mp he).1)
  · exact h e he

theorem layout_norm_cover {T:RootedTree} {s B i:Nat} {A:Holes} (L:Layout) (first:Nat→Int→Bool)
    (source:L.rows=rows T s A)
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (opt:AFGlobal.PhysicalOpt T s A B) {xs:List Entry}
    (h:∀ e∈xs,Real T s A L.cuts (i,e))
    (g:∃ e∈xs,Ready T s A L.cuts (L.policy T.vertices.length first) B (i,e)):
    ∃ e∈L.normalizeAt i xs,Ready T s A L.cuts (L.policy T.vertices.length first) B (i,e):=by
  unfold Layout.normalizeAt
  split
  next st=>
    let j:=i-L.offset
    have hieq:i=L.offset+j:=by have hh:=st.1.1;omega
    have hj:j<L.units.length:=st.1.2
    have hpre:L.cuts.pre i=beforeAt L.leading L.units j:=by rw [hieq];exact site_prefix L j (by omega)
    have hpost:L.cuts.post i=afterAt L.units L.terminal j:=by rw [hieq];exact site_post L j (by omega)
    have hcut:∃ r rs,L.cuts.post i=r::rs∧P2775Temporal.AFBridge.Station r:=by
      obtain ⟨r,rs,he,hc,ht⟩:=actual_after_station (terminal:=L.terminal) hj L.unitsReal
      exact ⟨r,rs,hpost.trans he,hc,ht⟩
    have sm:=zero_small_all_stations (P:=L.policy T.vertices.length first) (i:=i) (j:=j) (C:=L.cuts)
      (by exact source) vs ns va ha opt L.leading L.units L.terminal L.unitsReal hj hpre hpost rfl
    obtain ⟨e,he,hg⟩:=AFProgressNormalize.normalize_ready_cover h (.inr hcut) sm g
    have hi:i≠0:=by have hh:=st.2;omega
    exact ⟨e,by simpa [AFMainLocal.normalize,hi] using he,hg⟩
  next _=>exact g

-- A physical source layout exists directly from rows, with no arbitrary
-- station indexing or terminal assumptions.
theorem actual_layout {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A):
    ∃ L:Layout,L.rows=rows T s A:=by
  let X:=sourceNonterminal T s A
  have h:=group_units_ok X (source_nonterminal_ok vs va)
  generalize he:groupUnits X=Y at h
  cases Y with
  | mk lead us=>
    change lead++layerRows us=X∧(∀ r∈lead,AFZeroSmall.Plain r)∧(∀ u∈us,u.real) at h
    obtain ⟨hrows,hlead,hreal⟩:=h
    let term:=row T s A (T.dep s)
    have ht:term.terminal=true:=by simp [term,row]
    have hs:term.canStop=0:=by simp [term,row]
    let L:Layout:=⟨lead,us,term,hlead,hreal,ht,hs⟩
    exact ⟨L,by rw [rows_eq,source_rows_split vs ns];change lead++layerRows us++[term]=X++[term];rw [hrows]⟩

#print axioms site_prefix
#print axioms site_post
#print axioms layout_norm_real
#print axioms layout_norm_cover
#print axioms actual_layout
end AFSourceLayout
