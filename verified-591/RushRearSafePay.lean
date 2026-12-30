import RushRearSafeGraph
namespace P2775Temporal.Scan.FinalIntegration.RushRearSafe
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

inductive Buf (R : String → List Nat → Prop) : Op → Prop where
  | test (s t) : Buf R (.test s t)
  | calc (s) {xs} : Covers Machine xs → Buf R (.calc s xs)
  | rd {s v} {i x : Nat} : R s v → Index i v.length → v[i]?=some x → Machine x → Buf R (.read s i x)
  | wr {s v} {i x : Nat} : R s v → Index i v.length → Machine x → Buf R (.write s i x)
  | push (s) {i : Nat} : i<4001 → Buf R (.vector s (.push i))
  | make (s) {i : Nat} : i≤4001 → Buf R (.vector s (.make i))
  | drop (s) : Buf R (.vector s .drop)
  | sort (s) {v w} : v.length≤4000 → Covers (fun x : Nat => Machine x) v →
      List.Perm w v → Buf R (.sort s v w)

variable {R : String → List Nat → Prop}

theorem acc {s : String} {v xs : List Nat} {i c n : Nat} {p : Bool}
    (rel : R s v) (size : v.length≤4000) (sub : i+xs.length≤v.length)
    (read : ∀ j<xs.length, v[i+j]?=xs[j]?) (sum : c+xs.sum≤4001001)
    (push : n+xs.length≤4000) : Covers (Buf R) (accLog s p xs i c n) := by
  induction xs generalizing i c n with
  | nil => exact cons.mpr ⟨.test ..,nil⟩
  | cons x xs ih =>
    simp only [List.length_cons,List.sum_cons] at sub sum push read
    have old : v[i]?=some x := read 0 (by omega)
    have rd : Buf R (.read s i x) :=
      .rd rel (by unfold Index; omega) old (by unfold Machine; omega)
    rw [accLog]
    refine cat.mpr ⟨cat.mpr ⟨?_,?_⟩,ih (by omega) ?_ (by omega) (by omega)⟩
    · simp only [cons,nil,and_true]
      exact ⟨.test ..,rd,.calc _ (by simp only [cons,nil,and_true,Machine]; omega)⟩
    · split
      · exact cons.mpr ⟨rd,cons.mpr ⟨.push _ (by omega),nil⟩⟩
      · exact nil
    · intro j hj
      rw [show i+1+j=i+(j+1) by omega,read _ (by omega),List.getElem?_cons_succ]

theorem take_acc {s : String} {v : List Nat} {k c n : Nat} (p : Bool)
    (rel : R s v) (size : v.length≤999) (stop : k≤v.length)
    (sum : c+(v.take k).sum≤4001001) (bound : n≤999) :
    Covers (Buf R) (accLog s p (v.take k) 0 c n) := by
  refine acc rel (by omega) (by simp; omega) ?_ sum (by rw [List.length_take]; omega)
  intro j h
  rw [List.length_take] at h
  rw [Nat.zero_add,List.getElem?_take_of_lt (by omega)]

theorem adjust_ops {s : String} {f o : List Nat} {m c : Nat}
    (rf : R (s++".free") f) (ro : R (s++".occ") o)
    (cap : f.length+o.length≤999) (ok : MoveOK f o m c) (hm : m≤999) :
    Covers (Buf R) (TraceFinal.adjust s f o m c).1 := by
  obtain ⟨out,_,sl,_,_,len,vals,all,_,_⟩ := ok
  have sum := (all _ (Nat.le_refl _)).1
  have h := sl.1
  have init : Covers (Buf R) [.calc "count-m" [f.length,m,(f.length:Int)-m],
      .test "out>=0" (decide (0≤(f.length:Int)-m))] := by
    simp only [cons,nil,and_true]
    exact ⟨.calc _ (by simp only [cons,nil,and_true,Machine]; unfold Machine at out; omega),.test ..⟩
  unfold TraceFinal.adjust
  dsimp only
  split
  · rename_i pos
    rw [if_pos pos] at sum h
    rw [show ((f.length:Int)-m).toNat=((f.length:Int)-m).natAbs by omega]
    exact cat.mpr ⟨cat.mpr ⟨init,take_acc false rf (by omega) h sum (by decide)⟩,
      cons.mpr ⟨.make _ (by rw [List.length_drop]; omega),nil⟩⟩
  · rename_i neg
    rw [if_neg neg] at sum h
    have eq : (-((f.length:Int)-m)).toNat=((f.length:Int)-m).natAbs := by omega
    simp only [cppAdjust,if_neg neg,eq] at vals
    rw [eq]
    refine cat.mpr ⟨cat.mpr ⟨cat.mpr ⟨init,cons.mpr ⟨.make _ (by omega),nil⟩⟩,
      take_acc true ro (by omega) h sum (by omega)⟩,cons.mpr ⟨.sort _
        (by rw [List.length_append,List.length_take]; omega) ?_ (nearest_perm id _),nil⟩⟩
    intro x hx
    have := vals x ((nearest_perm id _).mem_iff.mpr hx)
    unfold Machine; omega

inductive PairVec (b : Vectors) (m : Nat) : String → List Nat → Prop where
  | yf : PairVec b m "yy.free" b.yf
  | yo : PairVec b m "yy.occ" b.yo
  | gf : PairVec b m "gg.free" b.gf
  | go : PairVec b m "gg.occ" b.go
  | yy : PairVec b m "yy" (cppAdjust b.yf b.yo (m-1)).2

theorem both_ops (b : Vectors) (m g c : Nat)
    (y : MoveOK b.yf b.yo (m-1) c)
    (p : MoveOK b.gf b.go g (c+(cppAdjust b.yf b.yo (m-1)).1))
    (sy : b.sizeY≤999) (sg : b.sizeG≤999) (hm : m≤999) (hg : g≤999) :
    Covers (Buf (PairVec b m)) (both b m g c).1 := by
  unfold Vectors.sizeY at sy
  unfold Vectors.sizeG at sg
  have len := y.2.2.2.2.2.1
  have vals := y.2.2.2.2.2.2.1
  simp only [both,adjust_val]
  refine cat.mpr ⟨cat.mpr ⟨cat.mpr ⟨adjust_ops .yf .yo (by omega) y (by omega),many ?_⟩,
    cons.mpr ⟨.test ..,cons.mpr ⟨.push _ (by omega),nil⟩⟩⟩,adjust_ops .gf .go sg p hg⟩
  intro i mi
  have lt := List.mem_range.mp mi
  have h := vals _ (List.getElem_mem lt)
  rw [List.getElem?_eq_getElem lt,Option.getD_some]
  have ix : Index i (cppAdjust b.yf b.yo (m-1)).2.length := by unfold Index; omega
  exact cons.mpr ⟨.rd .yy ix (List.getElem?_eq_getElem lt) (by unfold Machine; omega),
    cons.mpr ⟨.wr .yy ix (by unfold Machine; omega),nil⟩⟩

inductive PriceVec (v : Bins) : String → List Nat → Prop where
  | gg : PriceVec v "gg" v.G
  | ss : PriceVec v "ss" v.S
  | yy : PriceVec v "yy" v.Y

theorem price_ops {v : Bins} {d base : Nat} {r z : Pay}
    (hg : DepthVec v.G 999) (hs : DepthVec v.S 999) (hy : DepthVec v.Y 999)
    (hd : d≤999) (ok : PaySafe v d base r z) :
    Covers (Buf (PriceVec v)) (price v d base r z).1 := by
  obtain ⟨g,s,y,start,b,c,t,eq,lo,hi,_⟩ := ok
  have w : (if r=Pay.NONE then 0 else 1)+(if z=Pay.NONE then 0 else 1)≤2 := by
    split <;> split <;> decide
  have ir : indexPay r≤4 := by cases r <;> decide
  have iz : indexPay z≤4 := by cases z <;> decide
  obtain ⟨u,l⟩ := pay_reads d r z
  obtain ⟨_,_,u1,u2,s1,s2,_⟩ := offsets hd r z
  simp only [price,sum_eq,u,l,Option.getD_some]
  refine cat.mpr ⟨cat.mpr ⟨cat.mpr ⟨cat.mpr ⟨?_,
    take_acc false .gg hg.1 g.1.1 (by omega) (by decide)⟩,
    take_acc false .ss hs.1 s.1.1 (by omega) (by decide)⟩,
    take_acc false .yy hy.1 y.1.1 (by omega) (by decide)⟩,?_⟩
  · refine cons.mpr ⟨.calc _ ?_,nil⟩
    simp only [cons,nil,and_true,Machine]
    omega
  · simp only [cons,nil,and_true]
    exact ⟨.calc _ (by simp only [uTable,cons,nil,and_true,Machine]; omega),
      .calc _ (by simp only [sTable,cons,nil,and_true,Machine]; omega),
      .calc _ (by simp only [cons,nil,and_true,Machine]; omega)⟩

#print axioms acc
#print axioms take_acc
#print axioms adjust_ops
#print axioms both_ops
#print axioms price_ops
end P2775Temporal.Scan.FinalIntegration.RushRearSafe
