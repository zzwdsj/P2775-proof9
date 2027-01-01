import AFPhysical
namespace AFBoard
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local P2775Temporal P2775Temporal.Scan

def restoredBoard (T:RootedTree) (s:Nat) (A:Holes) (I:List Nat) : Holes :=
  fun x=>A x && !(decide (level T s x∈I ∧ x=ascent T s (level T s x)))

theorem board_subset (T:RootedTree) (s:Nat) (A:Holes) (I:List Nat) :
    ∀ x,restoredBoard T s A I x=true→A x=true := by
  intro x h
  unfold restoredBoard at h
  cases ha:A x <;> simp [ha] at h ⊢

theorem board_valid {T:RootedTree} {s:Nat} {A:Holes} (va:ValidHoles T.cutTree A) (I:List Nat):
    ValidHoles T.cutTree (restoredBoard T s A I):=
  fun x hx=>va _ (board_subset T s A I x hx)

theorem board_rear_equal (T:RootedTree) (s:Nat) (A:Holes) (I:List Nat) (h:0∉I) :
    ∀ x,level T s x=0→restoredBoard T s A I x=A x := by
  intro x hx
  simp [restoredBoard,hx,h]

theorem board_center (T:RootedTree) (s:Nat) (A:Holes) (I:List Nat) (i:Nat)
    (vs:T.valid s) (hi:i≤T.dep s):
    restoredBoard T s A I (ascent T s i)=(A (ascent T s i) && !(decide (i∈I))) := by
  simp [restoredBoard,(center_level vs hi).1]

theorem board_parent (T:RootedTree) (s:Nat) (A:Holes) (I:List Nat)
    (vs:T.valid s) (ns:s≠T.root) (h:1∉I):
    restoredBoard T s A I (T.par s)=A (T.par s) := by
  have hi:1≤T.dep s:=by have :=T.depth_step _ vs ns;omega
  have hh:=board_center T s A I 1 vs hi
  simpa [h] using hh

theorem sideHoles_unchanged (T:RootedTree) (s:Nat) (A:Holes) (I:List Nat) (i:Nat):
    sideHoles T s (restoredBoard T s A I) i=sideHoles T s A i := by
  unfold sideHoles
  congr 1
  apply List.filter_congr
  intro x hx
  by_cases h:level T s x=i ∧ x≠ascent T s i
  · have hn:¬(level T s x∈I∧x=ascent T s (level T s x)):=by
      intro he
      rw [h.1] at he
      exact h.2 he.2
    simp [restoredBoard,h,hn]
  · simp [h,restoredBoard]

def mark (I:List Nat) (r:Layer):Layer := AFVirtual.editLayer r (!(decide (r.idx∈I)))
theorem row_removed (T:RootedTree) (s:Nat) (A:Holes) (I:List Nat) (i:Nat)
    (vs:T.valid s) (hi:i≤T.dep s):
    row T s (restoredBoard T s A I) i=mark I (row T s A i) := by
  simp [row,mark,AFVirtual.editLayer,sideHoles_unchanged,board_center T s A I i vs hi]

theorem rows_removed (T:RootedTree) (s:Nat) (A:Holes) (I:List Nat) (vs:T.valid s):
    rows T s (restoredBoard T s A I)=(rows T s A).map (mark I) := by
  simp only [rows,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i hm
  have hh:=List.mem_range'_1.mp hm
  exact row_removed T s A I i vs (by omega)

open AFVirtual (Edit)
open AFSelection.Actual (editedLayers toRaw)
def ids (es:List Edit):List Nat :=
  (es.filter (fun e=>!e.keep)).map (fun e=>e.r.idx)
def layerIds (rs:List Layer):List Nat:=rs.map Layer.idx
def rawLayers (es:List Edit):List Layer:=es.map Edit.r

theorem ids_subset (es:List Edit) : (ids es).Sublist (layerIds (rawLayers es)) := by
  simp only [ids,layerIds,rawLayers,List.map_map,Function.comp_def]
  exact List.filter_sublist.map _
theorem idx_membership (es:List Edit) (e:Edit) (h:e∈es) :
    e.r.idx∈layerIds (rawLayers es) := by
  simp only [layerIds,rawLayers,List.map_map,Function.comp_def]
  exact List.mem_map.mpr ⟨e,h,rfl⟩

theorem mark_eq (r:Layer) (I J:List Nat) (h:r.idx∈I↔r.idx∈J):
    mark I r=mark J r := by
  unfold mark
  simp only [h]

theorem mark_outside (r:Layer) (I:List Nat) (h:r.idx∉I):mark I r=r := by
  cases r
  simp [mark,AFVirtual.editLayer] at h ⊢
  simp [h]

theorem editedLayers_mark (es:List Edit)
    (nd:(layerIds (rawLayers es)).Nodup) :
    editedLayers es=(rawLayers es).map (mark (ids es)) := by
  induction es with
  | nil=>rfl
  | cons e es ih=>
    have nd':¬e.r.idx∈layerIds (rawLayers es) ∧ (layerIds (rawLayers es)).Nodup :=
      List.nodup_cons.mp nd
    have hn:e.r.idx∉ids es:=fun hm=>nd'.1 ((ids_subset es).subset hm)
    have ht:=ih nd'.2
    have htail:(rawLayers es).map (mark (ids es)) =
        (rawLayers es).map (mark (ids (e::es))) := by
      apply List.map_congr_left
      intro r hr
      have hir:r.idx∈layerIds (rawLayers es):=List.mem_map.mpr ⟨r,hr,rfl⟩
      apply mark_eq
      cases he:e.keep
      · have hx:ids (e::es)=e.r.idx::ids es:=by simp [ids,he]
        rw [hx,List.mem_cons]
        constructor
        · intro h;exact Or.inr h
        · intro h;rcases h with h|h
          · exact False.elim (nd'.1 (h ▸ hir))
          · exact h
      · have hx:ids (e::es)=ids es:=by simp [ids,he]
        rw [hx]
    simp only [editedLayers,rawLayers,List.map_cons] at ht ⊢
    rw [show (es.map Edit.r).map (mark (ids (e::es)))=
      (es.map Edit.r).map (mark (ids es)) from htail.symm,←ht]
    congr 1
    unfold mark
    cases he:e.keep
    · have hx:ids (e::es)=e.r.idx::ids es:=by simp [ids,he]
      simp [he,hx]
    · have hx:ids (e::es)=ids es:=by simp [ids,he]
      simp [he,hx,hn]


theorem partition_mark (pre post:List Layer) (es:List Edit)
    (nd:(layerIds (pre++rawLayers es++post)).Nodup):
    (pre++rawLayers es++post).map (mark (ids es)) =
      pre++editedLayers es++post := by
  simp only [layerIds,List.map_append,List.Nodup,List.pairwise_append] at nd
  obtain ⟨⟨np,ne,hpe⟩,npost,hpost⟩:=nd
  have h1:pre.map (mark (ids es))=pre := by
    calc
      _=pre.map id:=by
        apply List.map_congr_left
        intro r hr
        apply mark_outside
        intro h
        have hm: r.idx∈(rawLayers es).map Layer.idx:=(ids_subset es).subset h
        exact hpe _ (List.mem_map.mpr ⟨r,hr,rfl⟩) _ hm rfl
      _=pre:=List.map_id _
  have h2:post.map (mark (ids es))=post := by
    calc
      _=post.map id:=by
        apply List.map_congr_left
        intro r hr
        apply mark_outside
        intro h
        have hm: r.idx∈(rawLayers es).map Layer.idx:=(ids_subset es).subset h
        exact hpost _ (List.mem_append.mpr (.inr hm)) _ (List.mem_map.mpr ⟨r,hr,rfl⟩) rfl
      _=post:=List.map_id _
  simp only [List.map_append,h1,h2,←editedLayers_mark es ne]

theorem physical_rows_partition (T:RootedTree) (s:Nat) (A:Holes) (vs:T.valid s)
    (pre post:List Layer) (es:List Edit)
    (hr:rows T s A=pre++rawLayers es++post):
    rows T s (restoredBoard T s A (ids es))=pre++editedLayers es++post := by
  rw [rows_removed T s A (ids es) vs,hr]
  have hd:(layerIds (rows T s A)).Nodup:=by rw [layerIds,row_indices];exact List.nodup_range'
  rw [hr] at hd
  exact partition_mark pre post es hd

theorem deleted_id_in_rows (T:RootedTree) (s:Nat) (A:Holes)
    (pre post:List Layer) (es:List Edit)
    (hr:rows T s A=pre++rawLayers es++post) (i:Nat) (hi:i∈ids es):
    0<i ∧ i≤T.dep s := by
  have hm:(i∈layerIds (rawLayers es)):=(ids_subset es).subset hi
  have h: i∈layerIds (rows T s A):=by
    rw [hr]
    simp only [layerIds,List.map_append]
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hm)))
  rw [layerIds,row_indices] at h
  have hh:=List.mem_range'_1.mp h
  omega

theorem deleted_centers_only (T:RootedTree) (s:Nat) (A:Holes) (I:List Nat)
    (x:Nat) (hA:A x=true) (hB:restoredBoard T s A I x=false) :
    level T s x∈I ∧ x=ascent T s (level T s x) := by
  unfold restoredBoard at hB
  simp [hA] at hB
  exact hB

theorem positive_removed_task (T:RootedTree) (s:Nat) (A:Holes)
    (pre post:List Layer) (es:List Edit)
    (hr:rows T s A=pre++rawLayers es++post) (x:Nat)
    (hA:A x=true) (hB:restoredBoard T s A (ids es) x=false) (Q:List ParkEntry):
    0<level T s x ∧ Tasks T s Q x := by
  obtain ⟨hi,hx⟩:=deleted_centers_only T s A (ids es) x hA hB
  obtain ⟨hpos,hcap⟩:=deleted_id_in_rows T s A pre post es hr (level T s x) hi
  refine ⟨hpos,?_⟩
  apply List.mem_append.mpr
  left
  exact mainRange_mem.mpr ⟨level T s x,hpos,by omega,hx⟩

end AFBoard

#print axioms AFBoard.board_subset
#print axioms AFBoard.board_valid
#print axioms AFBoard.board_rear_equal
#print axioms AFBoard.board_center
#print axioms AFBoard.board_parent
#print axioms AFBoard.sideHoles_unchanged
#print axioms AFBoard.row_removed
#print axioms AFBoard.rows_removed
#print axioms AFBoard.ids_subset
#print axioms AFBoard.idx_membership
#print axioms AFBoard.mark_eq
#print axioms AFBoard.mark_outside
#print axioms AFBoard.editedLayers_mark
#print axioms AFBoard.partition_mark
#print axioms AFBoard.physical_rows_partition
#print axioms AFBoard.deleted_id_in_rows
#print axioms AFBoard.deleted_centers_only
#print axioms AFBoard.positive_removed_task

