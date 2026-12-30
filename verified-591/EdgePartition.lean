import ChainFlow
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x : Nat} {A B : Holes} {p : PairList Nat}

theorem weight_perm {l r : List Nat} (h : l.Perm r) (f : Nat → Nat) :
    (l.map f).sum = (r.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem split_subset {l r : List Nat} (nl : l.Nodup) (nr : r.Nodup) (sub : l ⊆ r) :
    r.Perm (l ++ r.filter (fun z => !l.contains z)) := by
  let q := r.filter (fun z => !l.contains z)
  have disj : ∀ z∈l, z∉q := by
    intro z hz h
    simpa [q,hz] using (List.mem_filter.mp h).2
  have nq : q.Nodup := List.filter_sublist.nodup nr
  have nd : (l++q).Nodup := by
    exact List.pairwise_append.mpr ⟨nl,nq,fun z hz v hv e => disj z hz (e.symm ▸ hv)⟩
  apply same_points nr nd
  intro z
  simp only [List.mem_append,q,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    List.contains_iff_mem]
  by_cases h : z∈l
  · simp [h,sub h]
  · simp [h]

def otherEdges (T : RootedTree) (l : List Nat) :=
  (T.vertices.filter (· != T.root)).filter fun z => !l.contains z

def totalBill (T : RootedTree) (A B : Holes) :=
  ((T.vertices.filter (· != T.root)).map (edgeBill T A B)).sum

theorem split_bill {l} (down : Descent T s l y)
    (valid : ∀ z∈s::l, T.valid z) :
    totalBill T A B = (l.map (edgeBill T A B)).sum +
      ((otherEdges T l).map (edgeBill T A B)).sum := by
  obtain ⟨nd,lt⟩ := descent_simple down valid
  have sub : l ⊆ T.vertices.filter (· != T.root) := by
    intro z hz
    have ne : z≠T.root := by
      intro e
      have := lt z hz
      rw [e,T.root_depth] at this
      omega
    exact List.mem_filter.mpr ⟨valid z (.tail _ hz),by simp [ne]⟩
  have perm := split_subset (List.nodup_cons.mp nd).2 (List.filter_sublist.nodup T.nd) sub
  rw [totalBill,weight_perm perm,List.map_append,sum_join]
  rfl

theorem deep_price {l H} (d : Deep T s l u) (cy : Child T.par T.root u y)
    (h : RearPrep T s A (l++[u,y]) y H p)
    (vs : T.valid s) (va : ValidHoles T.cutTree A) :
    totalBill T A H = chainPrice T A s l u +
      net (volume T A (limb T u y)) (volume T H (limb T u y)) +
      ((otherEdges T (l++[u,y])).map (edgeBill T A H)).sum := by
  have down : Descent T s (l++[u,y]) y := by
    simpa [List.append_assoc] using d.down (.last cy)
  have valid := Walk.valid_vertices h.walk vs
  obtain ⟨a,r,head,e,_⟩ := h.chosen
  have sub : ∀ z∈s::(l++[u]), T.valid z := by
    intro z hz
    apply valid
    simp at hz ⊢
    exact hz.imp_right (fun g => g.imp_right (fun g => Or.inl g))
  have eq := d.chain_bill sub (a:=a) (r:=r) (q:=[y]) (by simpa using head)
    (fun z hz => h.clear z (by simp [hz])) (h.conserve va e)
  rw [split_bill down valid]
  congr 1
  rw [show l++[u,y]=l++[u]++[y] by simp,List.map_append,sum_join,eq]
  simp [edgeBill,child_bill (valid y (by simp)) cy]

#print axioms deep_price

end P2775Temporal
