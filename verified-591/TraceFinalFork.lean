import TraceFinalPay
namespace P2775Temporal.Scan.TraceFinal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

variable {T : RootedTree}

def payPairs (G : Adj T) (s : Nat) (A : Holes) (a : ForwardTables) (M B : Nat)
    (probe : Bool) (x : Ticket) : Code :=
  let f := x.2
  let d := f.h-1
  let b := G.vectors A (ascent T f.y 1) f.y
  let v := both b f.m f.g x.1
  let bins := Bins.mk v.2.2.1 (G.otherDepths A s f.y d) v.2.2.2
  let es : Log := [.test "probe" probe] ++
    if probe then [.read "h[w]" (T.par s) (A (T.par s)).toNat] else []
  notes (v.1++[.ticket x]) ++
    (payments.flatMap fun r =>
      (payments.flatMap fun z => payment a M B b.sizeG (G.otherSize A s f.y d)
        d f.base bins r z f.need es) ++ notes [.test "z<=NONE" false]) ++
    notes [.test "r<=NONE" false,.vector "yy" .drop,.vector "gg" .drop]

theorem pairs_val (G : Adj T) (s : Nat) (A : Holes) (a : ForwardTables) (M B : Nat)
    (probe : Bool) (x : Ticket) :
    commits (payPairs G s A a M B probe x)=G.atPayments s A a M B x.2 := by
  simp only [payPairs,commits_app,notes_nil,List.nil_append,List.append_nil,
    commits_many,payment_val,both_val,Adj.atPayments]
#print axioms pairs_val

structure Fork where
  b : Vectors
  d : Nat
  blocked : Nat
  chain : Nat
  probe : Bool
  need : Bool
  y : Nat

def forkFor (G : Adj T) (s : Nat) (A : Holes) : Seed → Fork
  | .child y => ⟨G.vectors A s y,0,0,0,false,false,y⟩
  | .probe y => ⟨G.vectors A s y,0,0,0,true,!A (T.par s),y⟩
  | .deep l u y =>
    let q := countChain A (l++[u])
    ⟨G.vectors A u y,q.d,q.blocked,q.cost,false,false,y⟩

def Fork.fixed (f : Fork) : Bool := !f.probe && decide (f.d=0)
def Fork.walk (f : Fork) := 2*(f.d+1+f.probe.toNat)+f.chain
def Fork.remain (f : Fork) (m : Nat) := (f.b.y0:Int)+f.b.gf.length-f.blocked-m

def mTest (f : Fork) (m : Nat) : Run Bool :=
  let g := f.remain m
  let u := (f.b.y0:Int)+f.b.gf.length
  let a : Log := [.calc "remain" [m,f.b.y0,u,u-f.blocked,g],.test "remain<0" (decide (g<0))]
  if g<0 then (a,false) else
  let b := a++[.test "remain>peer.size" (decide (g>f.b.sizeG))]
  if g>f.b.sizeG then (b,false) else
    (b++[.test "!probe" (!f.probe)]++
      (if f.probe then [] else [.test "!d" (decide (f.d=0))])++
      (if f.fixed then [.test "m!=y0" (decide (m≠f.b.y0))] else []),
      decide (f.fixed=true → m=f.b.y0))

theorem m_test (f : Fork) (m : Nat) :
    (mTest f m).2=true ↔ 0≤f.remain m ∧ f.remain m≤(f.b.sizeG:Int) ∧
      (f.fixed=true → m=f.b.y0) := by
  simp only [mTest]
  split
  · exact iff_of_false (by simp) (fun h => by have := h.1; omega)
  split
  · exact iff_of_false (by simp) (fun h => by have := h.2.1; omega)
  simp only [decide_eq_true_eq]
  exact ⟨fun h => ⟨by omega,by omega,h⟩,fun h => h.2.2⟩
#print axioms m_test

def mCode (f : Fork) (B : Nat) (kont : Ticket → Code) (m : Nat) : Code :=
  let t := mTest f m
  notes (.test "m<=size+1" true::t.1) ++ if t.2 then
    let g := (f.remain m).toNat
    let diff := (m:Int)-f.b.y0
    let cost := f.walk+diff.natAbs
    notes [.calc "2*(d+1+probe)+chainCost+abs" [f.d+1,f.d+1+f.probe.toNat,
      2*(f.d+1+f.probe.toNat),f.walk,diff,diff.natAbs,cost],
      .test "cost>budget" (decide (cost>B))] ++
    if cost>B then [] else
      kont (cost,⟨f.need,f.y,f.d+1,m,g,cost+(f.b.adjust m g).1⟩)
  else []

def scan (f : Fork) (B : Nat) (kont : Ticket → Code) : Code :=
  notes [.calc "y0" [f.b.yf.length,f.b.bit.toNat,f.b.y0]] ++
    (List.range' 1 f.b.sizeY).flatMap (mCode f B kont) ++ notes [.test "m<=size+1" false]

theorem scan_val (f : Fork) (B : Nat) (kont : Ticket → Code) :
    commits (scan f B kont)=
    (f.b.mScan f.blocked f.fixed f.need f.y (f.d+1) f.walk).flatMap fun x =>
      if x.1>B then [] else commits (kont x) := by
  simp only [scan,commits_app,notes_nil,List.nil_append,List.append_nil,commits_many,
    Vectors.mScan,List.flatMap_assoc]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro m _
  simp only [mCode,commits_app,notes_nil,List.nil_append,m_test,Fork.remain]
  split
  · simp only [commits_app,notes_nil,List.nil_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil]
    split <;> rfl
  · rfl
#print axioms scan_val

theorem m_ranges (f : Fork) {m : Nat} (mem : m∈List.range' 1 f.b.sizeY)
    (ok : (mTest f m).2=true) :
    1≤m ∧ m-1≤f.b.yf.length+f.b.yo.length ∧
    (f.remain m).toNat≤f.b.gf.length+f.b.go.length ∧
    ((f.remain m).toNat:Int)=f.remain m := by
  have h := List.mem_range'_1.mp mem
  have e := (m_test f m).mp ok
  unfold Vectors.sizeY at h
  unfold Vectors.sizeG at e
  omega
#print axioms m_ranges

theorem counted (G : Adj T) (s : Nat) (A : Holes) (z : Seed) :
    let f := forkFor G s A z
    f.b.mScan f.blocked f.fixed f.need f.y (f.d+1) f.walk=G.countedTickets s A z := by
  cases z with
  | child | probe => rfl
  | deep l u y =>
    have e := (chain_limits A (l++[u])).1
    have h : (countChain A (l++[u])).d≠0 := by simp [e]
    simp [forkFor,Fork.fixed,Fork.walk,Adj.countedTickets,h]
#print axioms counted

theorem site_eq (G : Adj T) {s : Nat} (vs : T.valid s) (ns : s≠T.root)
    (A : Holes) {z : Seed} (h : z∈G.seeds s) :
    (forkFor G s A z).b=G.vectors A (ascent T (tip z) 1) (tip z) := by
  obtain ⟨v,n,k⟩ := seed_site G vs ns h
  have e : ascent T (tip z) 1=(invocation z).center s := ((G.kid v n).mp k).2.2
  rw [e]; cases z <;> rfl
#print axioms site_eq

def atSeed (G : Adj T) (s : Nat) (A : Holes) (a : ForwardTables) (M B : Nat)
    (z : Seed) :=
  let f := forkFor G s A z
  scan f B (payPairs G s A a M B f.probe)

theorem seed_val (G : Adj T) (s : Nat) (A : Holes) (a : ForwardTables) (M B : Nat)
    (z : Seed) :
    commits (atSeed G s A a M B z)=(G.countedTickets s A z).flatMap fun x =>
      if x.1>B then [] else G.atPayments s A a M B x.2 := by
  simp only [atSeed,scan_val,counted,pairs_val]
#print axioms seed_val

end P2775Temporal.Scan.TraceFinal
