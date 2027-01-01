import AFOrdinaryMonge
namespace P2775Temporal.AFBridge
open Audit Round2

def RectEq (A B : Matrix) (n m : Nat) : Prop :=
  ∀ i j,i<n→j<m→A i j=B i j

theorem view_rect_eq (A : Matrix) (n m : Nat) : RectEq A (Round2.view A n m) n m :=
  fun _ _ i j=>(Round2.view_eq i j).symm

theorem minima_congr_rect {A B : Matrix} {n m : Nat} (e:RectEq A B n m) :
    minima A n m=minima B n m := by
  unfold minima
  split
  · rfl
  · rename_i h
    have v:view A n m=view B n m := by
      funext i j
      unfold view
      exact e _ _ (by omega) (by omega)
    rw [v]

theorem tab_congr {f g : Nat→Int} (n : Nat) (h:∀ i,i<n→f i=g i) : tab n f=tab n g := by
  unfold tab
  have e:(List.range n).map f=(List.range n).map g := List.map_congr_left (fun i m=>h i (List.mem_range.mp m))
  rw [e]

theorem cache_congr_rect {A B:Matrix} {n m:Nat} {out:List Nat}
    (e:RectEq A B n m) (good:∀ i,i<n→out[i]?.getD 0<m) :
    cache A n out=cache B n out := by
  unfold cache
  apply tab_congr
  intro i hi
  have q:=good i hi
  simp only [List.getElem?_toArray]
  exact e i _ hi q

theorem prepare_congr_rect {A B:Matrix} {n m:Nat} (hn:0<n) (hm:0<m)
    (e:RectEq A B n m) (mon:Audit.Monge B) :
    let a:=prepare A n m
    let b:=prepare B n m
    a.arg=b.arg ∧ a.bottom=b.bottom ∧ a.lo=b.lo ∧ a.h=b.h ∧ RectEq a.D b.D n m := by
  have ar:=minima_congr_rect e
  have bspec:=prepare_ok mon hn hm
  have y:∀ i,i<n→(minima B n m).out[i]?.getD 0<m := by
    intro i hi
    obtain ⟨w,we,b⟩:=answer_at bspec.first hi
    change (minima B n m).out[i]?=some w at we
    rw [we]
    exact b.1
  have lo:cache A n (minima A n m).out=cache B n (minima B n m).out := by
    rw [ar]
    exact cache_congr_rect e y
  let la:=cache A n (minima A n m).out
  let lb:=cache B n (minima B n m).out
  have dr:RectEq (normT A la) (normT B lb) m n := by
    intro j i hj hi
    unfold normT
    rw [show la=lb from lo,e _ _ hi hj]
  have br:=minima_congr_rect dr
  have z:∀ j,j<m→(minima (normT B lb) m n).out[j]?.getD 0<n := by
    intro j hj
    obtain ⟨w,we,b⟩:=answer_at bspec.second hj
    change (minima (normT B lb) m n).out[j]?=some w at we
    rw [we]
    exact b.1
  have hc:cache (normT A la) m (minima (normT A la) m n).out=
      cache (normT B lb) m (minima (normT B lb) m n).out := by
    rw [br]
    exact cache_congr_rect dr z
  exact ⟨ar,br,lo,hc,fun i j hi hj=>dr j i hj hi⟩

theorem seek_congr_range (a b:Nat→Bool) (f i:Nat)
    (e:∀ x,i≤x→x<i+f→a x=b x) :
    seek a f i=seek b f i := by
  induction f generalizing i with
  | zero=>rfl
  | succ f ih=>
    rw [seek,seek,e i (by omega) (by omega)]
    split
    · rw [ih (i+1) (by intro x lo hi;exact e x (by omega) (by omega))]
    · rfl

theorem seek_charge_range (a:Nat→Bool) (f i:Nat) :
    (seek a f i).1≤i+f := by
  induction f generalizing i with
  | zero=>simp [seek]
  | succ f ih=>
    rw [seek]
    split
    · have h:=ih (i+1)
      dsimp only;omega
    · simp

theorem edges_congr_rect {A B:Matrix} {n m:Nat} (e:RectEq A B n m)
    (d:Int) (l r:Nat) (js:List Nat) (good:∀ j∈js,j<m) :
    edges A n d l r js=edges B n d l r js := by
  induction js generalizing l r with
  | nil=>rfl
  | cons j js ih=>
    have jm:=good j (by simp)
    have a:seek (fun i=>decide (A i j>d)) (n-l) l=seek (fun i=>decide (B i j>d)) (n-l) l :=
      seek_congr_range _ _ _ _ (by intro x low high;rw [e x j (by omega) jm])
    let x:=seek (fun i=>decide (B i j>d)) (n-l) l
    let start:=max r (x.1+1)
    have b:seek (fun i=>decide (A i j≤d)) (n-start) start=seek (fun i=>decide (B i j≤d)) (n-start) start :=
      seek_congr_range _ _ _ _ (by intro y low high;rw [e y j (by omega) jm])
    rw [edges,edges,a]
    change _=_
    rw [show max r ((seek (fun i=>decide (B i j>d)) (n-l) l).1+1)=start from rfl,b]
    rw [ih _ _ (fun j m=>good j (by simp [m]))]

theorem stream_congr_rect {a b:Tables} {n m:Nat} (hh:a.h=b.h) (e:RectEq a.D b.D n m)
    (d h:Int) : stream a n m d h=stream b n m d h := by
  unfold stream
  have eq:Round2.bucket a m h=Round2.bucket b m h := by simp [Round2.bucket,hh]
  rw [eq]
  exact edges_congr_rect e d 0 0 _ (fun j jm=>List.mem_range.mp (List.mem_filter.mp jm).1)

theorem layers_congr_rect {a b:Tables} {n m:Nat} (hh:a.h=b.h) (e:RectEq a.D b.D n m)
    (p:Priority) (d:Int) (k:Nat) :
    Round2.layers p a n m d k=Round2.layers p b n m d k := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [Round2.layers,ih,stream_congr_rect hh e d k]

theorem rounds_congr_rect {a b:Tables} {n m:Nat} (hh:a.h=b.h) (e:RectEq a.D b.D n m)
    (p:Priority) (k:Nat) :
    rounds p a n m k=rounds p b n m k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    have b:=layers_congr_rect hh e p k (k+1)
    simp only [rounds,ih,Round2.budget,b]

theorem select_four_congr_rect {A B:Matrix} {n m:Nat}
    (e:RectEq A B n m) (mon:Audit.Monge B) (p:Priority) :
    selectFour A p n m=selectFour B p n m := by
  unfold selectFour
  split
  · rfl
  · rename_i h
    have q:=prepare_congr_rect (by omega) (by omega) e mon
    have z:=rounds_congr_rect q.2.2.2.1 q.2.2.2.2 p 4
    dsimp only at q ⊢
    rw [q.1,q.2.1,z]

#print axioms minima_congr_rect
#print axioms prepare_congr_rect
#print axioms seek_congr_range
#print axioms edges_congr_rect
#print axioms stream_congr_rect
#print axioms layers_congr_rect
#print axioms rounds_congr_rect
#print axioms select_four_congr_rect


theorem top_congr_rect {A B:Matrix} {p:Priority} {n m i d j:Nat}
    (e:RectEq A B n m) (hi:i<n) (hh:(prepare A n m).h=(prepare B n m).h) :
    Bridge.Top A p n m i d j↔Bridge.Top B p n m i d j := by
  have near:∀ b,b<m→(Bridge.Near A m i d b↔Bridge.Near B m i d b) := by
    intro b bm
    unfold Bridge.Near
    constructor <;> intro h u um
    · rw [←e i b hi bm,←e i u hi um];exact h u um
    · rw [e i b hi bm,e i u hi um];exact h u um
  unfold Bridge.Top
  constructor
  · intro h
    refine ⟨h.1,(near j h.1).mp h.2.1,?_⟩
    intro u um une
    have q:=h.2.2 u um ((near u um).mpr une)
    simpa [hh] using q
  · intro h
    refine ⟨h.1,(near j h.1).mpr h.2.1,?_⟩
    intro u um une
    have q:=h.2.2 u um ((near u um).mp une)
    simpa [hh] using q

theorem dispatch_ok_rect {A B:Matrix} {n m:Nat} (e:RectEq A B n m)
    (mon:Audit.Monge B) (p:Priority) : Bridge.Contract A p n m (Bridge.dispatch A p n m) := by
  by_cases small:m≤3 ∨ n≤2
  · exact Bridge.dispatch_ok p (by intro a b;omega)
  · have hn:0<n:=by omega
    have hm:0<m:=by omega
    have z:¬(n=0∨m=0):=by omega
    have deq:Bridge.dispatch A p n m=Bridge.dispatch B p n m := by
      simp [Bridge.dispatch,z,small,select_four_congr_rect e mon p]
    have q:=Bridge.dispatch_ok (A:=B) (n:=n) (m:=m) p (fun _ _=>mon)
    have h:=prepare_congr_rect hn hm e mon
    rw [deq]
    constructor
    · intro i j ij
      obtain ⟨hi,d,hd,w⟩:=q.sound i j ij
      exact ⟨hi,d,hd,(top_congr_rect e hi h.2.2.2.1).mpr w⟩
    · intro i d hi hd hm
      obtain ⟨j,ij,w⟩:=q.cover i d hi hd hm
      exact ⟨j,ij,(top_congr_rect e hi h.2.2.2.1).mpr w⟩
    · exact q.perRow
    · exact q.count
    · exact q.probes

def oneProbes (A : Matrix) (n m : Nat) : Nat :=
  if n=0∨m=0 then 0 else if m≤3∨n≤2 then 2*n*m else 2*(minima A n m).cmp

theorem one_probes_rect {A B:Matrix} {n m:Nat} (e:RectEq A B n m)
    (mon:Audit.Monge B) : oneProbes A n m≤37*n+25*m := by
  unfold oneProbes
  split
  · omega
  · split
    · rename_i sm
      have b:=small_select_probes n m sm
      have q:=Nat.mul_le_mul_right m (Nat.mul_le_mul_right n (show 2≤5 by decide))
      omega
    · have q:=minima_linear (rect_of_monge mon n m)
      rw [←minima_congr_rect e] at q
      omega

def ordinaryProbes (pref:Int→Int) (r:CurveRun) (g:BatchGroup) :=
  if 5≤g.tag then (Bridge.dispatch (ordinaryMatrix pref r g) (ordinaryPriority r)
    (groupWidth g) r.items.length).probes
  else oneProbes (ordinaryMatrix pref r g) (groupWidth g) r.items.length

theorem ordinary_probe_bound (pref:Int→Int) (r:CurveRun) (g:BatchGroup)
    (mon:Audit.Monge (Round2.view (ordinaryMatrix pref r g) (groupWidth g) r.items.length)) :
    ordinaryProbes pref r g≤37*groupWidth g+25*r.items.length := by
  unfold ordinaryProbes
  have e:=view_rect_eq (ordinaryMatrix pref r g) (groupWidth g) r.items.length
  split
  · exact (dispatch_ok_rect e mon (ordinaryPriority r)).probes
  · exact one_probes_rect e mon

theorem ordinary_four_contract (pref:Int→Int) (r:CurveRun) (g:BatchGroup)
    (mon:Audit.Monge (Round2.view (ordinaryMatrix pref r g) (groupWidth g) r.items.length)) :
    Bridge.Contract (ordinaryMatrix pref r g) (ordinaryPriority r) (groupWidth g) r.items.length
      (Bridge.dispatch (ordinaryMatrix pref r g) (ordinaryPriority r) (groupWidth g) r.items.length) :=
   dispatch_ok_rect (view_rect_eq _ _ _) mon _

#print axioms top_congr_rect
#print axioms dispatch_ok_rect
#print axioms one_probes_rect
#print axioms ordinary_probe_bound
#print axioms ordinary_four_contract

end P2775Temporal.AFBridge