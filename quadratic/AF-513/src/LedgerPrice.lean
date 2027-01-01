import ScanLedger
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

variable {X Y U V : List Nat} {es : List Receipt} {c k : Nat}

def book (T : RootedTree) (s : Nat) (X Y U V : List Nat) (c k : Nat) : Ledger :=
  ⟨level T s,X,Y,U,V,c,k⟩

theorem balance_first (hx : OnAxis T s X) (hy : OnAxis T s Y) :
    balanceAt (level T s) X Y 0=0 := by
  have z (L : List Nat) (h : OnAxis T s L) : L.countP (past (level T s) 0)=0 := by
    apply List.countP_eq_zero.mpr
    intro x m
    exact fun e => Nat.not_le_of_lt (h x m) (of_decide_eq_true e)
  rw [balanceAt,z _ hx,z _ hy]
  rfl
#print axioms balance_first

theorem balance_final (vs : T.valid s) (X Y : List Nat) :
    balanceAt (level T s) X Y (T.dep s)=(X.length : Int)-Y.length := by
  have z (L : List Nat) : L.countP (past (level T s) (T.dep s))=L.length :=
    List.countP_eq_length.mpr (fun x _ => decide_eq_true (level_cap vs x))
  rw [balanceAt,z,z]
#print axioms balance_final

theorem rel_anchor (vs : T.valid s) (ns : s≠T.root) (X Y : List Nat) (c : Nat) (lo : 0<i) :
    balanceAt (level T s) (List.replicate c (T.par s)++X) Y i =
      balanceAt (level T s) X Y i + c := by
  have e := anchor vs ns Y X c lo
  unfold balanceAt at *
  omega
#print axioms rel_anchor

theorem book_prices (vs : T.valid s) (ns : s≠T.root) (X Y U V : List Nat) (c k : Nat) :
    let B := book T s X Y U V c k
    totals B.init 0 (T.dep s)=lineBill (level T s) X (List.replicate c (T.par s)++Y) (T.dep s) ∧
    totals B.rel 0 (T.dep s)=lineBill (level T s) (List.replicate k (T.par s)++U) V (T.dep s) := by
  constructor
  · apply congrArg List.sum
    apply List.map_inj_left.mpr
    intro i m
    rw [anchor vs ns _ _ _ (List.mem_range'_1.mp m).1]
    rfl
  · apply congrArg List.sum
    apply List.map_inj_left.mpr
    intro i m
    rw [rel_anchor vs ns _ _ _ (List.mem_range'_1.mp m).1]
    rfl
#print axioms book_prices

theorem Replay.priced (h : Replay T s A t (rows T s A) es n)
    (vs : T.valid s) (ns : s≠T.root) (neg : t.b≤0)
    (hx : OnAxis T s X) (hy : OnAxis T s Y) (hu : OnAxis T s U) (hv : OnAxis T s V)
    (align : ∀ e∈es, (book T s X Y U V t.b.natAbs (t.a+t.l)).Local e) :
    X.length=t.b.natAbs+Y.length ∧ t.a+t.l+U.length=V.length ∧
    n=fees es + lineBill (level T s) X (List.replicate t.b.natAbs (T.par s)++Y) (T.dep s) +
      lineBill (level T s) (List.replicate (t.a+t.l) (T.par s)++U) V (T.dep s) := by
  have rd : (book T s X Y U V t.b.natAbs (t.a+t.l)).Reads 0 t := by
    constructor
    · simp only [Ledger.init,book,balance_first hx hy]; omega
    · simp only [Ledger.rel,book,balance_first hu hv]; omega
  obtain ⟨a,b,p⟩ := h.account (i:=0) (row_indices T s A) rd align
  obtain ⟨d,e⟩ := book_prices vs ns X Y U V t.b.natAbs (t.a+t.l)
  rw [d,e] at p
  simp only [Nat.zero_add,Ledger.init,Ledger.rel,book,balance_final vs] at a b
  exact ⟨by omega,by omega,p⟩
#print axioms Replay.priced

end Scan
end P2775Temporal
