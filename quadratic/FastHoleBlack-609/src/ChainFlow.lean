import DeepRegion
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x : Nat} {A B : Holes} {p : PairList Nat}

theorem volume_one_more {R Q : Region} (vu : T.valid u) (no : Q u ≠ true)
    (part : ∀ z, R z=true ↔ z=u ∨ Q z=true) :
    volume T A R = volume T A Q + (A u).toNat := by
  have perm := List.perm_cons_erase vu
  have miss := (List.nodup_cons.mp (perm.nodup_iff.mp T.nd)).1
  have eq : (T.vertices.erase u).countP (fun z => A z && R z) =
      (T.vertices.erase u).countP (fun z => A z && Q z) := by
    apply List.countP_congr
    intro z hz
    have ne : z≠u := fun e => miss (e ▸ hz)
    simp only [Bool.and_eq_true,part,ne,false_or]
  have yes := (part u).mpr (.inl rfl)
  unfold volume
  rw [List.Perm.countP_eq _ perm,List.Perm.countP_eq (fun z => A z && Q z) perm]
  cases h : A u <;> simp [List.countP_cons,yes,h,Bool.eq_false_iff.mpr no,eq]

theorem unary_volume (vu : T.valid u) (nu : u≠T.root)
    (va : T.valid a) (c : Child T.par T.root u a) (nf : ¬ForkAt T u a) :
    volume T A (subtreeSide T u) = volume T A (subtreeSide T a) + (A u).toNat := by
  apply volume_one_more vu _ (fun _ => subtreeSide_only vu nu va c nf)
  rw [subtreeSide,c.2]
  exact mt limb_true.mp (center_not_branch _ _ _)

theorem sum_join (l r : List Nat) : (l++r).sum=l.sum+r.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,Nat.add_assoc]

def edgeBill (T : RootedTree) (A B : Holes) (v : Nat) :=
  cutBill T A B (T.safeSide v)

def blockedList (A : Holes) (l : List Nat) := l.filter fun z => !A z

def fromStart (T : RootedTree) (s z : Nat) := T.dep z - T.dep s

theorem Deep.flow_prefix {l q r : List Nat} (d : Deep T s l u)
    (valid : ∀ z∈s::(l++[u]), T.valid z) (head : l++[u]++q=a::r)
    (clear : ∀ z∈l, B z=true)
    (bal : volume T A (limb T s a)=volume T B (limb T s a)) :
    volume T A (subtreeSide T u) = volume T B (subtreeSide T u) + (blockedList A l).length ∧
    ((l++[u]).map (edgeBill T A B)).sum + ((blockedList A l).map (fromStart T s)).sum =
      (blockedList A l).length * (l.length+1) := by
  induction d generalizing r q with
  | @first u ne c =>
    simp at head
    obtain ⟨rfl,_⟩ := head
    simp [subtreeSide,c.2,blockedList,edgeBill,child_bill (valid u (by simp)) c,bal,net]
  | @next l u v d c nf ih =>
    have sub : ∀ z∈s::(l++[u]), T.valid z := by
      intro z hz
      apply valid
      simp at hz ⊢
      exact hz.imp_right (fun g => g.imp_right (fun h => Or.inl h))
    have vu := sub u (by simp)
    have vv := valid v (by simp)
    have nu := (approach_end d.approach).2
    obtain ⟨eq,fee⟩ := ih (q:=[v]++q) (r:=r) sub
      (by simpa [List.append_assoc] using head) (fun z hz => clear z (by simp [hz]))
    rw [unary_volume vu nu vv c nf,unary_volume (A:=B) vu nu vv c nf,clear u (by simp)] at eq
    have flow : volume T A (subtreeSide T v) =
        volume T B (subtreeSide T v)+(blockedList A (l++[u])).length := by
      unfold blockedList at *
      cases h : A u <;> simp [h] at eq ⊢ <;> omega
    have ev : edgeBill T A B v=(blockedList A (l++[u])).length := by
      rw [edgeBill,child_bill vv (show Child T.par T.root (T.par v) v from ⟨c.1,rfl⟩)]
      change net (volume T A (subtreeSide T v)) (volume T B (subtreeSide T v))=_
      unfold net
      omega
    have depth : fromStart T s u=l.length+1 := by
      have := (d.depths sub).1
      unfold fromStart
      omega
    refine ⟨flow,?_⟩
    rw [List.map_append,sum_join]
    simp only [List.map_singleton,List.sum_cons,List.sum_nil,Nat.add_zero,ev,
      List.length_append,List.length_singleton,Nat.mul_succ]
    unfold blockedList at fee ⊢
    cases h : A u <;> simp [h,sum_join,depth,Nat.mul_succ,Nat.succ_mul] at fee ⊢ <;> omega

#print axioms Deep.flow_prefix

theorem Deep.descent {l} (d : Deep T s l u) : Descent T s (l++[u]) u := by
  cases d with
  | first _ c => exact .last c
  | next d c _ => exact d.down (.last c)

theorem descent_metric {l} (down : Descent T s l u)
    (valid : ∀ z∈s::l, T.valid z) :
    Walk T.cutTree.edge s l u ∧
    ∀ z∈l, T.dep z = T.dep s + T.cutTree.distance s z := by
  induction down with
  | @last s a c =>
    have va := valid a (by simp)
    have edge := child_edge T (valid s (by simp)) va c
    refine ⟨.cons edge (.nil _),?_⟩
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    simpa only [CutTree.distance,edge.2.2,c.2] using T.depth_step z va c.1
  | @more s a l y c down ih =>
    have va := valid a (by simp)
    have edge := child_edge T (valid s (by simp)) va c
    have step := T.depth_step a va c.1
    rw [c.2] at step
    obtain ⟨tail,metric⟩ := ih (fun z hz => valid z (.tail _ hz))
    have no := (List.nodup_cons.mp (descent_simple (.more c down) valid).1).1
    refine ⟨.cons edge tail,?_⟩
    intro z hz
    have eq : T.cutTree.distance s z = T.cutTree.distance a z + 1 :=
      all_in_branch edge tail (branch_self edge.2.2) no z hz
    rcases List.mem_cons.mp hz with e|h
    · subst z
      simpa only [CutTree.distance,edge.2.2] using step
    have := metric z h
    omega

theorem Deep.blocked {l} (d : Deep T s l u)
    (valid : ∀ z∈s::(l++[u]), T.valid z) :
    (blockedList A (l++[u])).length = blockedCount T A (chainRegion l u) := by
  have nd := (List.nodup_cons.mp (descent_simple d.descent valid).1).2
  unfold blockedCount volume
  rw [List.countP_eq_length_filter]
  apply List.Perm.length_eq
  apply same_points (List.filter_sublist.nodup nd) (List.filter_sublist.nodup T.nd)
  intro z
  simp only [blockedList,List.mem_filter,chainRegion,List.contains_iff_mem,Bool.and_eq_true]
  exact ⟨fun h => ⟨valid z (.tail _ h.1),h.2,h.1⟩,fun h => ⟨h.2.2,h.2.1⟩⟩

def chainPrice (T : RootedTree) (A : Holes) (s : Nat) (l : List Nat) (u : Nat) :=
  blockedCount T A (chainRegion l u) * (l.length+1) -
    ((blockedList A (l++[u])).map (T.cutTree.distance s)).sum

theorem Deep.chain_bill {l q r : List Nat} (d : Deep T s l u)
    (valid : ∀ z∈s::(l++[u]), T.valid z) (head : l++[u]++q=a::r)
    (clear : ∀ z∈l, B z=true)
    (bal : volume T A (limb T s a)=volume T B (limb T s a)) :
    ((l++[u]).map (edgeBill T A B)).sum = chainPrice T A s l u := by
  have fee := (d.flow_prefix valid head clear bal).2
  have eq : (blockedList A (l++[u])).map (T.cutTree.distance s) =
      (blockedList A (l++[u])).map (fromStart T s) := by
    apply List.map_congr_left
    intro z hz
    have := (descent_metric d.descent valid).2 z (List.mem_filter.mp hz).1
    unfold fromStart
    omega
  have depth : fromStart T s u=l.length+1 := by
    have := (d.depths valid).1
    unfold fromStart
    omega
  rw [chainPrice,← d.blocked valid,eq]
  unfold blockedList at fee ⊢
  cases h : A u <;> simp [h,sum_join,depth,Nat.succ_mul] at fee ⊢ <;> omega

#print axioms Deep.chain_bill

end P2775Temporal
