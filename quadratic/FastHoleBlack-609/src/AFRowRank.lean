import AFActualOrdinaryLedger
import AFParkingCover
namespace P2775Temporal.AFBridge

def relativePrices (a:List Int) (o:Int) := a.map (fun x=>x-o)

theorem item_relative (a:List Int) (o:Int) (i:Nat) (hi:i<a.length) :
    Rows.item (relativePrices a o) i=Rows.item a i-o := by
  simp [Rows.item,relativePrices,List.getElem?_eq_getElem hi]

theorem relative_order (a:List Int) (o:Int) (sa:Rows.Sorted a) :
    (relativePrices a o).Pairwise (·≤·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj ij
  have r:=sa i j (by omega) (by simpa [relativePrices] using hj)
  simp [relativePrices,Rows.item,List.getElem?_eq_getElem (by simpa [relativePrices] using hi : i<a.length),
    List.getElem?_eq_getElem (by simpa [relativePrices] using hj : j<a.length)] at r ⊢
  omega

theorem ordered_to_sorted {a:List Int} (h:a.Pairwise (·≤·)) : Rows.Sorted a := by
  intro i j ij jm
  by_cases z:i=j
  · simp [z]
  · have e:=List.pairwise_iff_getElem.mp h i j (by omega) jm (by omega)
    simpa [Rows.item,List.getElem?_eq_getElem (by omega : i<a.length),List.getElem?_eq_getElem jm] using e

theorem relative_pref (a:List Int) (o:Int) (i:Nat) (hi:i≤a.length) :
    Rows.pref a o i=AFProject.pref (relativePrices a o) i := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    rw [Rows.pref,ih (by omega)]
    unfold AFProject.pref
    rw [List.take_succ_eq_append_getElem (by simpa [relativePrices] using hi : i<(relativePrices a o).length),
      AFKernels.sum_append_int]
    simp [relativePrices,Rows.item,List.getElem?_eq_getElem (by omega : i<a.length),Int.add_assoc]

theorem cut_relative {a b:List Int} (o:Int) {p q:Nat} (h:Rows.Cut a b p q) :
    Rows.Cut (relativePrices a o) (relativePrices b o) p q := by
  refine ⟨by simpa [relativePrices] using h.old,by simpa [relativePrices] using h.new,?_,?_⟩
  · intro qp pl
    have pl':p<a.length:=by simpa [relativePrices] using pl
    rw [item_relative _ _ _ (by have:=h.new;omega),item_relative _ _ _ pl']
    have e:=h.left qp pl'
    omega
  · intro ql pp
    have ql':q<b.length:=by simpa [relativePrices] using ql
    rw [item_relative _ _ _ (by have:=h.old;omega),item_relative _ _ _ ql']
    have e:=h.right ql' pp
    omega

theorem cut_count_unique (a b:List Int) (sa:Rows.Sorted a) (sb:Rows.Sorted b)
    {p q u v:Nat} (h:Rows.Cut a b p q) (g:Rows.Cut a b u v)
    (eq:p+q=u+v) : q=v := by
  have impossible : ∀ p q u v:Nat,Rows.Cut a b p q→Rows.Cut a b u v→p+q=u+v→q<v→False := by
    intro p q u v h g eq lt
    have pp:0<p:=by omega
    have ul:u<a.length:=by have z:=h.old;omega
    have ql:q<b.length:=by have z:=g.new;omega
    have vp:0<v:=by omega
    have x:=h.right ql pp
    have y:=g.left vp ul
    have z:=sa u (p-1) (by omega) (by have z:=h.old;omega)
    have w:=sb q (v-1) (by omega) (by have z:=g.new;omega)
    omega
  by_cases lt:q<v
  · exact False.elim (impossible p q u v h g eq lt)
  · by_cases gt:v<q
    · exact False.elim (impossible u v p q g h eq.symm gt)
    · omega

theorem take_old_cut (x:Int) (a b:List Int) (p q:Nat)
    (sb:Rows.Sorted b) (h:Rows.Cut a b p q) (head:∀ y∈b,x≤y) :
    Rows.Cut (x::a) b (p+1) q := by
  refine ⟨by simp;have:=h.old;omega,h.new,?_,?_⟩
  · intro qp pp
    have pa:p<a.length:=by simp at pp;omega
    have l:=h.left qp pa
    simpa [Rows.item,Nat.add_comm 1 p] using l
  · intro qb pp
    cases p with
    | zero=>simpa [Rows.item,List.getElem?_eq_getElem qb] using head b[q] (List.getElem_mem qb)
    | succ p=>
      have z:=h.right qb (by omega)
      simpa [Rows.item] using z

theorem take_new_cut (y:Int) (a b:List Int) (p q:Nat)
    (sa:Rows.Sorted a) (h:Rows.Cut a b p q) (head:∀ x∈a,y<x) :
    Rows.Cut a (y::b) p (q+1) := by
  refine ⟨h.old,by simp;have:=h.new;omega,?_,?_⟩
  · intro qp pp
    cases q with
    | zero=>simpa [Rows.item,List.getElem?_eq_getElem pp] using head a[p] (List.getElem_mem pp)
    | succ q=>
      have z:=h.left (by omega) pp
      simpa [Rows.item] using z
  · intro qb pp
    have ql:q<b.length:=by simp at qb;omega
    have z:=h.right ql pp
    simpa [Rows.item] using z

theorem merge_take_cut (a b:List Int) (n:Nat) (sa:a.Pairwise (·≤·)) (sb:b.Pairwise (·≤·))
    (hn:n≤a.length+b.length) :
    let r:=AFProject.mergeTake n a b
    r.g+r.w=n ∧ Rows.Cut a b r.g r.w := by
  induction n generalizing a b with
  | zero=>
    change 0+0=0 ∧ Rows.Cut a b 0 0
    exact ⟨rfl,⟨by omega,by omega,by intros;omega,by intros;omega⟩⟩
  | succ n ih=>
    cases a with
    | nil=>
      cases b with
      | nil=>simp at hn
      | cons y b=>
        have s:=(List.pairwise_cons.mp sb).2
        have h:=ih [] b (by simp) s (by simp at hn ⊢;omega)
        dsimp [AFProject.mergeTake,AFProject.addNew]
        exact ⟨by have:=h.1;omega,take_new_cut y [] b _ _ (by simp [Rows.Sorted,Rows.item]) h.2 (by simp)⟩
    | cons x a=>
      cases b with
      | nil=>
        have s:=(List.pairwise_cons.mp sa).2
        have h:=ih a [] s (by simp) (by simp at hn ⊢;omega)
        dsimp [AFProject.mergeTake,AFProject.addOld]
        exact ⟨by have:=h.1;omega,take_old_cut x a [] _ _ (by simp [Rows.Sorted,Rows.item]) h.2 (by simp)⟩
      | cons y b=>
        have s:=(List.pairwise_cons.mp sa)
        have t:=(List.pairwise_cons.mp sb)
        by_cases z:x≤y
        · have h:=ih a (y::b) s.2 sb (by simp at hn ⊢;omega)
          simp only [AFProject.mergeTake,z,if_true,AFProject.addOld]
          refine ⟨by have:=h.1;omega,take_old_cut x a (y::b) _ _ (ordered_to_sorted sb) h.2 ?_⟩
          intro w wm
          rcases List.mem_cons.mp wm with rfl|wm
          · exact z
          · exact Int.le_trans z (t.1 w wm)
        · have h:=ih (x::a) b sa t.2 (by simp at hn ⊢;omega)
          simp only [AFProject.mergeTake,z,if_false,AFProject.addNew]
          refine ⟨by have:=h.1;omega,take_new_cut y (x::a) b _ _ (ordered_to_sorted sa) h.2 ?_⟩
          intro w wm
          rcases List.mem_cons.mp wm with rfl|wm
          · omega
          · exact Int.lt_of_lt_of_le (by omega) (s.1 w wm)

theorem tape_rank (a b:List Int) (o:Int) (sa:Rows.Sorted a) (sb:Rows.Sorted b) (n:Nat)
    (hn:n≤a.length+b.length) :
    (Rows.build a b o).cnt n=(AFProject.mergeTake n (relativePrices a o) (relativePrices b o)).w := by
  obtain ⟨p,pc,cc,_⟩:=(Rows.finished sa sb o).2.2.2.2 n hn
  have h:=merge_take_cut (relativePrices a o) (relativePrices b o) n (relative_order a o sa)
    (relative_order b o sb) (by simpa [relativePrices] using hn)
  exact cut_count_unique _ _ (ordered_to_sorted (relative_order a o sa))
    (ordered_to_sorted (relative_order b o sb)) (cut_relative o cc) h.2 (pc.trans h.1.symm)

#print axioms relative_pref
#print axioms cut_count_unique
#print axioms merge_take_cut
#print axioms tape_rank


theorem row_rank_eq (r:Rows.Row) (h:Rows.Good r) (x:Bridge.State) :
    Bridge.rank (Rows.req r) x=
      (AFProject.mergeClamped (relativePrices r.past r.origin) (relativePrices r.next r.origin)
        (Bridge.s (Rows.req r) x)).w := by
  let z:=Bridge.s (Rows.req r) x
  let n:=min z.toNat (r.past.length+r.next.length)
  have hn:n≤r.past.length+r.next.length:=Nat.min_le_right _ _
  have clip:(Round2.clip 0 (r.past.length+r.next.length:Nat) z).toNat=n := by
    unfold Round2.clip n
    omega
  unfold Bridge.rank
  change (Rows.build r.past r.next r.origin).cnt
    ((Round2.clip 0 (r.past.length+r.next.length:Nat) z).toNat)=_
  rw [clip,tape_rank r.past r.next r.origin h.old.sorted h.new.sorted n hn]
  unfold AFProject.mergeClamped AFProject.clampRank
  simp [relativePrices,n,z]

theorem row_relative_match (r:Rows.Row) (h:Rows.Good r) (rs:List Scan.Layer) (W:List Int)
    (d:r.d=rs.length) (H:r.H=AFPrice.centerCount rs) (F:r.F=AFPrice.centerFee 0 rs)
    (G:relativePrices r.past r.origin=AFPrice.priceList 0 rs)
    (w:relativePrices r.next r.origin=W) : AFHighActual.RowMatch (Rows.req r) rs W := by
  have g:= (Rows.represents h).1
  have ww:= (Rows.represents h).2
  have gl: r.past.length=(AFPrice.priceList 0 rs).length := by
    simpa [relativePrices] using congrArg List.length G
  have wl:r.next.length=W.length:=by simpa [relativePrices] using congrArg List.length w
  refine ⟨d,H,F,gl,?_,wl,?_,?_⟩
  · intro x xl xh
    change x≤(r.past.length:Int) at xh
    have e:=g x.toNat (by omega)
    rw [Int.toNat_of_nonneg xl] at e
    rw [e,relative_pref r.past r.origin x.toNat (by omega),G]
  · intro x xl xh
    change x≤(r.next.length:Int) at xh
    have e:=ww x.toNat (by omega)
    rw [Int.toNat_of_nonneg xl] at e
    rw [e,relative_pref r.next r.origin x.toNat (by omega),w]
  · intro x
    rw [row_rank_eq r h x,G,w]

#print axioms row_rank_eq
#print axioms row_relative_match

end P2775Temporal.AFBridge