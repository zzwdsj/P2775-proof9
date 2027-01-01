import AFReadyDispatch
import AFSourceCausalFinal
namespace P2775Temporal.AFBridge
open Round2 Audit AFSparse

theorem ordinary_rect_eq (pref:Int→Int) (r:CurveRun) (g:BatchGroup) (lo:g.A≤g.B) :
    RectEq (ordinaryMatrix pref r g) (AFSparse.mat pref 1099511627776 r g) (groupWidth g) r.items.length := by
  intro i j hi hj
  rw [ordinary_matrix_extend pref r g i j lo hj]
  unfold AFSparse.mat Round2.batch AFSparse.row
  dsimp only
  rw [AFSparse.col_exact r hj]
  simp [AFSparse.item,List.getElem?_eq_getElem hj]

theorem ordinary_priority_eq (r:CurveRun) (j:Nat) (hj:j<r.items.length) :
    ordinaryPriority r j=(AFSparse.col r j).priority := by
  rw [AFSparse.col_exact r hj]
  rfl

theorem small_win_congr {A B:Matrix} {p q:Priority} {n m i:Nat}
    (e:RectEq A B n m) (pe:∀ j,j<m→p j=q j) (hi:i<n) (hm:0<m)
    (sm:m≤3∨n≤2) (d:Nat) :
    Bridge.smallWin A p m i d=Bridge.smallWin B q m i d := by
  obtain ⟨j,jh,jt⟩:=Bridge.smallWin_ok sm hm A p i d
  obtain ⟨k,kh,kt⟩:=Bridge.smallWin_ok sm hm B q i d
  have near {b:Nat} (bm:b<m):Bridge.Near A m i d b↔Bridge.Near B m i d b:=by
    unfold Bridge.Near
    constructor <;> intro h u um
    · rw [←e i b hi bm,←e i u hi um];exact h u um
    · rw [e i b hi bm,e i u hi um];exact h u um
  have x:=jt.2.2 k kt.1 ((near kt.1).mpr kt.2.1)
  have y:=kt.2.2 j jt.1 ((near jt.1).mp jt.2.1)
  rw [if_pos sm] at x y
  rw [pe j jt.1,pe k kt.1] at x
  have eq:j=k:=by omega
  rw [jh,kh,eq]

theorem flatmap_on {α β:Type} {xs:List α} {f g:α→List β} (h:∀ x∈xs,f x=g x) : xs.flatMap f=xs.flatMap g := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [h x (by simp),ih (fun x m=>h x (by simp [m]))]

theorem filtermap_on {α β:Type} {xs:List α} {f g:α→Option β} (h:∀ x∈xs,f x=g x) : xs.filterMap f=xs.filterMap g := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>rw [List.filterMap_cons,List.filterMap_cons,h x (by simp),ih (fun x m=>h x (by simp [m]))]

theorem changed_congr {a b x y:RowOpt} {n:Nat}
    (h:∀ i,i<n→a i=b i) (g:∀ i,i<n→x i=y i) :
    changed a x n=changed b y n := by
  unfold changed
  apply filtermap_on
  intro i im
  unfold changeAt
  rw [h i (List.mem_range.mp im),g i (List.mem_range.mp im)]

theorem budget_priority_congr {A:Matrix} {n m:Nat} {t:Tables}
    (spec:TableSpec A n m t) (p q:Priority) (pe:∀ j,j<m→p j=q j)
    (d i:Nat) (hi:i<n) :
    (Round2.budget p t n m d).atRow i=(Round2.budget q t n m d).atRow i := by
  obtain ⟨j,je,jm,jv,jw⟩:=(budget_ok spec p d).2.2 i hi
  obtain ⟨k,ke,km,kv,kw⟩:=(budget_ok spec q d).2.2 i hi
  have w:Winner A q t m i d j:=by
    refine ⟨jm,jv,?_⟩
    intro u um uv
    have zz:=jw u um uv
    unfold wins at zz ⊢
    rwa [pe u um,pe j jm] at zz
  have eq:=winner_unique w (show Winner A q t m i d k from ⟨km,kv,kw⟩)
  rw [je,ke,eq]

theorem rounds_priority_calls {A:Matrix} {n m:Nat} {t:Tables}
    (spec:TableSpec A n m t) (p q:Priority) (pe:∀ j,j<m→p j=q j) (d:Nat) :
    (rounds p t n m d).calls=(rounds q t n m d).calls ∧
    ∀ i,i<n→(rounds p t n m d).prev i=(rounds q t n m d).prev i := by
  induction d with
  | zero=>simp [rounds]
  | succ d ih=>
    have eq:=budget_priority_congr spec p q pe d
    constructor
    · change (rounds p t n m d).calls++changed (rounds p t n m d).prev (Round2.budget p t n m d).atRow n=
        (rounds q t n m d).calls++changed (rounds q t n m d).prev (Round2.budget q t n m d).atRow n
      rw [ih.1,changed_congr ih.2 eq]
    · exact eq

theorem select_four_priority_calls {A:Matrix} {n m:Nat} (mon:Audit.Monge A)
    (p q:Priority) (pe:∀ j,j<m→p j=q j) :
    (selectFour A p n m).calls=(selectFour A q n m).calls := by
  unfold selectFour
  split
  · rfl
  · exact (rounds_priority_calls (prepare_ok mon (by omega) (by omega)) p q pe 4).1

theorem dispatch_calls_congr {A B:Matrix} {n m:Nat} (mon:Audit.Monge B)
    (e:RectEq A B n m) (p q:Priority) (pe:∀ j,j<m→p j=q j) :
    (Bridge.dispatch A p n m).calls=(Bridge.dispatch B q n m).calls := by
  unfold Bridge.dispatch
  split
  · rfl
  · split
    · rename_i z sm
      change (List.range n).flatMap (Bridge.rows A p m)=(List.range n).flatMap (Bridge.rows B q m)
      apply flatmap_on
      intro i im
      unfold Bridge.rows
      have eq:Bridge.smallWin A p m i=Bridge.smallWin B q m i:=by
        funext d
        exact small_win_congr e pe (List.mem_range.mp im) (by omega) sm d
      rw [eq]
    · rw [select_four_congr_rect e mon p,select_four_priority_calls mon p q pe]

theorem exact_ordinary_selector (pref:Int→Int) (r:CurveRun) (g:BatchGroup)
    (ker:AFSparse.RowKernel pref 1099511627776 r g)
    (sort:r.items.Pairwise fun a b=>a.shift≤b.shift) :
    exactOrdinaryRule pref r g=AFSparse.actual pref 1099511627776 r g := by
  let A:=ordinaryMatrix pref r g
  let B:=AFSparse.mat pref 1099511627776 r g
  let p:=ordinaryPriority r
  let q:=fun j=>(AFSparse.col r j).priority
  let n:=groupWidth g
  let m:=r.items.length
  have hm:0<m:=by simp [m,CurveRun.items]
  have mon:Audit.Monge B:=Round2.batch_monge ker.kernel (by intro i j h; unfold AFSparse.row;omega) (AFSparse.col_sorted r sort)
  have eq:RectEq A B n m:=ordinary_rect_eq pref r g ker.kernel.range
  have pq:∀ j,j<m→p j=q j:=ordinary_priority_eq r
  unfold exactOrdinaryRule AFSparse.actual
  dsimp only
  by_cases tag:g.tag<5
  · rw [if_pos tag,if_neg (by omega : ¬5≤g.tag)]
    change oneDispatch A p n m=(if m≤3∨n≤2 then _ else _)
    unfold oneDispatch
    split
    · have hz:n=0:=by omega
      change []=(if m≤3∨n≤2 then (List.range n).flatMap (fun i=>(Bridge.rowLoop (Bridge.smallWin B q m i) i 1).2) else (List.range n).filterMap (fun i=>((minima B n m).out[i]?).map (fun j=>(i,j))))
      simp [hz]
    · split
      · rename_i z sm
        change (List.range n).flatMap (fun i=>(Bridge.rowLoop (Bridge.smallWin A p m i) i 1).2)=(List.range n).flatMap (fun i=>(Bridge.rowLoop (Bridge.smallWin B q m i) i 1).2)
        apply flatmap_on
        intro i im
        have ee:Bridge.smallWin A p m i=Bridge.smallWin B q m i:=by
          funext d
          exact small_win_congr eq pq (List.mem_range.mp im) hm sm d
        rw [ee]
      · rename_i z sm
        change (List.range n).filterMap (fun i=>((minima A n m).out[i]?).map (fun j=>(i,j)))=(List.range n).filterMap (fun i=>((minima B n m).out[i]?).map (fun j=>(i,j)))
        rw [minima_congr_rect eq]
  · rw [if_neg tag,if_pos (by omega : 5≤g.tag)]
    exact dispatch_calls_congr mon eq p q pq

#print axioms ordinary_rect_eq
#print axioms ordinary_priority_eq
#print axioms small_win_congr
#print axioms changed_congr
#print axioms budget_priority_congr
#print axioms rounds_priority_calls
#print axioms select_four_priority_calls
#print axioms dispatch_calls_congr
#print axioms exact_ordinary_selector
end P2775Temporal.AFBridge