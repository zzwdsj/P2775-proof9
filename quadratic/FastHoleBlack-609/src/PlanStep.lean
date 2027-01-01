import SourceBins
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}
variable {es : List Receipt} {e : Receipt} {P : List Pulse} {q : Pulse} {Y : List Nat}

structure Layout.Fit (L : Layout T s A) (e : Receipt) : Prop where
  aligned : L.ledger.Local e
  price : raw e.layer e.pick≤L.limit e.layer.idx
  side : e.pick.m=(L.side e.layer.idx).length
  stop : e.pick.stop=stopAt L.Q e.layer.idx

theorem Layout.step (L : Layout T s A) (mq : q∈L.P) (hi : q.idx≤T.dep s)
    (ht : t.need=pending L.j q.idx) (av : q.use.length≤t.a)
    (last : q.idx=T.dep s → q.emit.length=0) :
    ∃ U D, let e : Receipt := ⟨row T s A q.idx,L.pick q,U,D⟩
           Legal e.layer t e.pick ∧ Drawn T s A t e ∧ L.Fit e ∧
             (out e.layer t e.pick).need=pending L.j (q.idx+1) := by
  have lo := L.sch.pos _ mq
  have st := L.stops _ mq
  have hp : (L.pick q).give=giveAt L.j q.idx := rfl
  have hm : (L.pick q).m=(picked T s A q.idx (L.b++L.F.map Prod.fst)).length := rfl
  obtain ⟨cap,price⟩ := plan_prefix L.va L.debt L.plan lo hp hm
  obtain ⟨use,rel,_⟩ := L.sch.row_bounds L.vs mq hi st
  obtain ⟨debit,next⟩ := pending_step ht hp (row T s A q.idx)
  have park : q.stop≤(row T s A q.idx).canStop ∧ (q.idx=T.dep s → q.stop=0) := by
    rw [st,stopAt]
    split
    · rename_i m
      obtain ⟨b,mb,eq⟩ := List.mem_map.mp m
      have h : BranchAt T s q.idx := by rw [← eq]; exact ⟨_,(L.sch.good.1 _ mb).2⟩
      have pr := h.choose_spec
      exact ⟨Nat.le_of_eq ((row_stop L.vs lo).mpr h).symm,
        fun he => False.elim ((Nat.ne_of_lt pr.interior) he)⟩
    · exact ⟨Nat.zero_le _,fun _ => rfl⟩
  have legal : Legal (row T s A q.idx) t (L.pick q) := by
    refine ⟨debit,cap,park.1,?_,?_,av,?_,rel⟩
    · change q.stop≤1
      rw [st,stopAt]; split <;> decide
    · intro term
      have eq : q.idx=T.dep s := of_decide_eq_true term
      exact ⟨park.2 eq,last eq⟩
    · change q.use.length≤1+q.stop
      omega
  obtain ⟨U,D,dr⟩ := row_draw L.vs L.va lo hi legal
  obtain ⟨sc,w⟩ := L.source_bin lo hi
  obtain ⟨em,us⟩ := L.sch.ordered.pulse mq
  refine ⟨U,D,legal,dr,⟨⟨?_,use,em,us⟩,?_,rfl,st⟩,next⟩
  · have len : U.length=own (row T s A q.idx) t (L.pick q)+(L.pick q).m := dr.size
    rw [L.debt.center L.vs lo hi ht hp] at len
    exact sc.trans len.symm
  · change raw (row T s A q.idx) (L.pick q)≤L.limit q.idx
    rw [Layout.limit,w]
    exact price
#print axioms Layout.step

theorem Layout.beginning (L : Layout T s A) : L.ledger.Reads 0 L.entry := by
  obtain ⟨hx,hy,hu,hv⟩ := L.axes
  have neg := L.neg
  constructor
  · simp only [Layout.ledger,Ledger.init,book,balance_first hx hy]; omega
  · simp only [Layout.ledger,Ledger.rel,book,balance_first hu hv]; omega
#print axioms Layout.beginning

theorem Layout.ending (L : Layout T s A) (rd : L.ledger.Reads (T.dep s) t)
    (hn : t.need=pending L.j (T.dep s+1)) (cnt : Counts t.a t.l []) : Done t := by
  have eq := rd.initial
  simp only [Layout.ledger,Ledger.init,book,balance_final L.vs] at eq
  have len := L.total
  have z : t.a=0 ∧ t.l=0 := by
    generalize ha : t.a=a at cnt
    generalize hl : t.l=l at cnt
    cases cnt
    exact ⟨rfl,rfl⟩
  exact ⟨z.1,z.2,by omega,hn.trans (L.debt.ends L.vs).2.1⟩
#print axioms Layout.ending


theorem counts_tail {l : Nat} (cnt : Counts a l (q::P)) :
    q.use.length≤a ∧ Counts (a-q.use.length+if q.stop=1 then l else 0)
      (q.emit.length+if q.stop=1 then 0 else l) P := by
  cases cnt with
  | cons h r => exact ⟨h,r⟩
#print axioms counts_tail

theorem counts_last {l : Nat} (cnt : Counts a l [q]) : q.emit.length=0 := by
  have r := (counts_tail cnt).2
  have z (a l : Nat) (c : Counts a l []) : l=0 := by cases c; rfl
  have := z _ _ r
  omega
#print axioms counts_last

theorem Layout.walk (L : Layout T s A) (endAt : i+m=T.dep s)
    (sub : P ⊆ L.P) (ix : P.map Pulse.idx=List.range' (i+1) m)
    (cnt : Counts t.a t.l P) (hn : t.need=pending L.j (i+1)) (rd : L.ledger.Reads i t) :
    ∃ es n, Replay T s A t ((List.range' (i+1) m).map (row T s A)) es n ∧
      es.map receiptKey=P.map pulseKey ∧ ∀ e∈es, L.Fit e := by
  induction m generalizing i P t with
  | zero =>
    have nil : P=[] := by simpa using ix
    subst P
    rw [Nat.add_zero] at endAt
    subst i
    exact ⟨[],0,.nil (L.ending rd hn cnt),rfl,by simp⟩
  | succ m ih =>
    cases P with
    | nil => simp [List.range'_succ] at ix
    | cons q P =>
      rw [List.map_cons,List.range'_succ,List.cons.injEq] at ix
      obtain ⟨idx,rest⟩ := ix
      obtain ⟨av,tail⟩ := counts_tail cnt
      have last : q.idx=T.dep s → q.emit.length=0 := by
        intro eq
        have zero : m=0 := by omega
        rw [zero] at rest
        have nil : P=[] := by simpa using rest
        subst P
        exact counts_last cnt
      obtain ⟨U,D,leg,dr,fit,next⟩ := L.step (sub (.head _)) (by omega) (by rw [idx]; exact hn) av last
      have rd' := Ledger.step rd idx fit.aligned leg dr
      let t' := out (row T s A q.idx) t (L.pick q)
      change L.ledger.Reads q.idx t' at rd'
      rw [idx] at rd'
      change t'.need=pending L.j (q.idx+1) at next
      rw [idx] at next
      obtain ⟨es,n,r,link,h⟩ := ih (t:=t') (i:=i+1) (P:=P) (by omega)
        (fun _ h => sub (.tail _ h)) rest tail next rd'
      rw [List.range'_succ,List.map_cons]
      have eq : row T s A (i+1)=row T s A q.idx := congrArg _ idx.symm
      rw [eq]
      refine ⟨_,_,Replay.cons leg dr r,?_,?_⟩
      · rw [List.map_cons,List.map_cons,link]
        rfl
      · intro e me
        rcases List.mem_cons.mp me with rfl|he
        · exact fit
        · exact h _ he
#print axioms Layout.walk

theorem Layout.replay (L : Layout T s A) :
    ∃ es n, Replay T s A L.entry (rows T s A) es n ∧
      es.map receiptKey=L.P.map pulseKey ∧ ∀ e∈es, L.Fit e :=
  L.walk (i:=0) (m:=T.dep s) (by omega) (fun _ h => h) L.indices L.cnt
    (L.debt.ends L.vs).1.symm L.beginning
#print axioms Layout.replay

end Scan
end P2775Temporal
