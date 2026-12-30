import FinalIntegrationTape
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

variable (G : Adj T) (s : Nat) (A : Holes) (M B : Nat)
theorem acc_tape (site : String) (b : Bool) (xs : List Nat) (i v n : Nat) :
    strip event (accLog site b xs i v n)=[] := by
  induction xs generalizing i v n with
  | nil => rfl
  | cons x xs ih => rw [accLog,strip_app,ih]; sweep_tape
#print axioms acc_tape

theorem both_tape (b : Vectors) (m g c : Nat) : strip event (both b m g c).1=[] := by
  have h (site : String) (f o : List Nat) (n k : Nat)
      (a : site≠"cur") (r : site≠"rows") :
      strip event (adjust site f o n k).1=[] := by
    unfold adjust
    dsimp only
    split <;> simp only [strip_app,strip_cons,strip_nil,event,acc_tape,if_neg a,if_neg r,
      String.reduceEq,if_false,List.nil_append]
  simp only [both,strip_app,h "yy" _ _ _ _ (by decide) (by decide),
    h "gg" _ _ _ _ (by decide) (by decide)]
  sweep_tape
#print axioms both_tape

theorem route_tape (l : List (Bool × Nat)) (i j : Nat) :
    strip event (routeOps l i j)=[] := by
  induction l generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases x
    rw [routeOps]
    split <;> rw [strip_app,ih] <;> rfl
#print axioms route_tape

theorem pay_tape (p q d base : Nat) (v : Bins) (r z : Pay) (need : Bool)
    (es : Log) (h : strip event es=[]) :
    strip ins (TraceFinal.payment a M B p q d base v r z need es)=[] := by
  have al : strip event (allowedTest p q d r z).1=[] := by
    unfold allowedTest
    dsimp only
    split
    · sweep_tape
    split
    · sweep_tape
    split <;> sweep_tape
  have ft : strip event (fitsTest v r z).1=[] := by
    unfold fitsTest
    dsimp only
    split
    · rfl
    split <;> rfl
  have pr : strip event (price v d base r z).1=[] := by
    simp only [price,strip_app,acc_tape,List.append_nil]; rfl
  simp only [TraceFinal.payment,strip_ite,strip_notes,strip_app,al,ft,pr,
    grid_tape _ _ _ _ _ _ h (route_tape ..),strip_nil,List.nil_append,ite_self]
#print axioms pay_tape

theorem pairs_tape (b : Bool) (x : Ticket) :
    strip ins (payPairs G s A a M B b x)=[] := by
  have e : strip event ([.test "probe" b] ++
      if b then [.read "h[w]" (T.par s) (A (T.par s)).toNat] else [])=[] := by
    cases b <;> rfl
  simp only [payPairs,strip_notes,strip_app,strip_many,both_tape,
    pay_tape _ _ _ _ _ _ _ _ _ _ _ e]
  sweep_tape
#print axioms pairs_tape

theorem seed_tape (z : Seed) : strip ins (atSeed G s A a M B z)=[] := by
  have h (f : Fork) (m : Nat) : strip event (mTest f m).1=[] := by
    unfold mTest
    dsimp only
    split
    · rfl
    split
    · rfl
    sweep_tape
  simp only [atSeed,TraceFinal.scan,mCode,strip_app,strip_many,strip_ite,strip_notes,
    strip_cons,h,pairs_tape]
  sweep_tape
#print axioms seed_tape
end P2775Temporal.Scan.FinalIntegration
