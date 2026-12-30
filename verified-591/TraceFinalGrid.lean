import TraceFinalCore
namespace P2775Temporal.Scan.TraceFinal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

-- Taking a prefix loses the first failure. The interpreter runs that test
-- and runs the loop-exhaustion test only on natural exhaustion.
def loop {α : Type} (tag : String) (test : α → Run Bool) (body : α → Code) :
    List α → Code
  | [] => notes [.test tag false]
  | x::xs =>
    let h := test x
    notes (.test tag true::h.1) ++
      if h.2 then body x ++ loop tag test body xs else []

theorem loop_val {α : Type} (tag : String) (test : α → Run Bool) (body : α → Code)
    (xs : List α) :
    commits (loop tag test body xs)=
      (xs.takeWhile (fun x => (test x).2)).flatMap fun x => commits (body x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [loop,commits_app,notes_nil,List.nil_append,List.takeWhile_cons]
    split
    · rw [commits_app,ih,List.flatMap_cons]
    · rfl
#print axioms loop_val

theorem loop_stop {α : Type} (tag : String) (test : α → Run Bool) (body : α → Code)
    (xs ys : List α) (x : α) (h : ∀ y∈xs, (test y).2=true) (stop : (test x).2=false) :
    loop tag test body (xs++x::ys)=
      (xs.flatMap fun y => notes (.test tag true::(test y).1) ++ body y) ++
        notes (.test tag true::(test x).1) := by
  induction xs with
  | nil => simp [loop,stop]
  | cons y xs ih =>
    rw [List.cons_append,loop,if_pos (h y (.head _)),ih (fun z m => h z (.tail _ m))]
    simp only [List.flatMap_cons,List.append_assoc]
#print axioms loop_stop

def offer (M H B : Nat) (x : Item) : Code :=
  let t := x.1
  let c := left t
  let n := t.a+t.l
  let width := notes [.calc "a+l" [t.a,t.l,n],.test "a+l>=M" (decide (M≤n))]
  width ++ if M≤n then [] else
    notes [.read "holes" 1 H,.test "max(c,need)>holes" (decide (max c t.need.toNat>H))] ++
    if max c t.need.toNat>H then [] else
      let v := x.2-c-t.l-t.a
      let sums : Op := .calc "val+a+l+c" [v,v+t.a,v+t.a+t.l,x.2]
      notes [sums,.test ">budget" (decide (x.2>B))] ++
      if x.2>B then [] else
        let tag := 2*c+t.need.toNat
        notes [.calc "init offset" [2*c,tag,tag*M,tag*M+t.a,(tag*M+t.a)*M,initId M t],sums] ++
        [.store x]

theorem offer_val (M H B : Nat) (x : Item) :
    commits (offer M H B x)=if offerAt M H B x then [x] else [] := by
  simp only [offer,commits_app,notes_nil,List.nil_append,offerAt,decide_eq_true_eq]
  split
  · rw [if_neg (by omega)]; rfl
  rw [commits_app,notes_nil,List.nil_append]
  split
  · rw [if_neg (by omega)]; rfl
  rw [commits_app,notes_nil,List.nil_append]
  split
  · rw [if_neg (by omega)]; rfl
  rw [if_pos (by omega),commits_app,notes_nil,List.nil_append]; rfl
#print axioms offer_val

theorem filter_items {α : Type} (xs : List α) (f : α → Item) (p : Item → Bool) :
    (xs.flatMap fun x => if p (f x) then [f x] else [])=(xs.map f).filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,ih,List.map_cons,List.filter_cons]
    split <;> simp_all
#print axioms filter_items

def direct (base : List Nat) (M H B : Nat) : Code :=
  let p := cppPrefix base
  notes ([.vector "base" (.make (base.length-1)),.vector "base" (.push (base.length-1))] ++
    prefixOps "p" base) ++
  ((List.range p.length).flatMap fun l =>
    let v := p[l]?.getD 0
    notes [.read "p" l v] ++ offer M H B (⟨0,l,0,false⟩,v+l)) ++
  notes [.test "l<len(p)" false]

theorem direct_val (base : List Nat) (M H B : Nat) :
    commits (direct base M H B)=(directCalls base).filter (offerAt M H B) := by
  simp only [direct,commits_app,commits_many,notes_nil,List.nil_append,List.append_nil,offer_val]
  exact filter_items _ (fun l => (⟨0,l,0,false⟩,(cppPrefix base)[l]?.getD 0+l)) _
#print axioms direct_val

def outer (d : Grid) (M B k : Nat) : Run Bool :=
  if k<M then
    let v := (cppPrefix d.ready)[k]?.getD 0
    let u := d.price+v
    ([.test "a<M" true,.read "A" k v,.calc "price+A+a+c" [u,u+k,u+k+d.c],
      .test "<=budget" (decide (u+k+d.c≤B))],decide (u+k+d.c≤B))
  else ([.test "a<M" false],false)

theorem outer_val (d : Grid) (M B k : Nat) : (outer d M B k).2=d.outer M B k := by
  by_cases h : k<M <;> simp [outer,Grid.outer,h]
#print axioms outer_val

-- This needs neither an inner iteration nor an accepted offer.
theorem outer_read (d : Grid) {M k : Nat} (m : k∈d.as) (h : k<M) (B : Nat) :
    k<(cppPrefix d.ready).length ∧
    Op.read "A" k ((cppPrefix d.ready)[k]?.getD 0) ∈ (outer d M B k).1 := by
  exact ⟨List.mem_range.mp m,by simp [outer,h]⟩
#print axioms outer_read

def valOps (d : Grid) (k l : Nat) : Log :=
  let u := (cppPrefix d.ready)[k]?.getD 0
  let v := (cppPrefix d.locked)[l]?.getD 0
  [.read "A" k u,.read "L" l v,.calc "price+A+L" [d.price+u,d.val k l]]

def inner (d : Grid) (a : ForwardTables) (M B k l : Nat) : Run Bool :=
  if k+l<M then
    let v := d.val k l
    let t := (d.item k l).2
    let es := [.test "a+l<M" true] ++ valOps d k l ++
      [.calc "+a+l+c" [v+k,v+k+l,t],.test "<=budget" (decide (t≤B))]
    if t≤B then pre (es++valOps d k l) (gate a 0 B ((d.item k l).1,v))
    else (es,false)
  else ([.test "a+l<M" false],false)

theorem inner_val (d : Grid) (a : ForwardTables) (M B k l : Nat) :
    (inner d a M B k l).2=d.atInner a M B k l := by
  by_cases h : k+l<M <;> by_cases e : (d.item k l).2≤B <;>
    simp [inner,Grid.atInner,h,e,pre,gate_val]
#print axioms inner_val

theorem inner_read (d : Grid) {a : ForwardTables} {n M k l : Nat} {rs : List Layer}
    (u : Located a n 1 rs) (w : M≤n) (c : d.c≤n) (h : k+l<M)
    (B : Nat) (p : (d.item k l).2≤B) :
    (∀ z∈gateCells B 0 (d.item k l).1, z.valid a) ∧
    (inner d a M B k l).2=cppGuard B rs ((d.item k l).1,d.val k l) := by
  have col : CppColumns n (d.item k l).1 := by
    simp only [CppColumns,Grid.item,right,left]; omega
  have e := gate_read u ((d.item k l).1,d.val k l) col B
  exact ⟨e.1,by simp only [inner,h,p,if_true,pre,e.2.2]⟩
#print axioms inner_read

def grid (d : Grid) (a : ForwardTables) (M B : Nat) (needOps build : Log) : Code :=
  notes [.calc "price+c" [d.price,d.c,d.price+d.c],.test ">budget" (decide (d.price+d.c>B))] ++
  if d.price+d.c>B then [] else
    notes (build ++ prefixOps "A" d.ready ++ prefixOps "L" d.locked) ++
    loop "a<len(A)" (outer d M B) (fun k =>
      loop "l<len(L)" (inner d a M B k) (fun l =>
        notes needOps ++ offer M (a.count holes 1) B (d.item k l)) d.ls) d.as

theorem grid_val (d : Grid) (a : ForwardTables) (M B : Nat) (es build : Log) :
    commits (grid d a M B es build)=d.atLoop a M B := by
  rw [grid,commits_app,notes_nil,List.nil_append,Grid.atLoop]
  split
  · rfl
  simp only [commits_app,notes_nil,List.nil_append,loop_val,inner_val,outer_val,offer_val,
    flat_filter,filter_items]
#print axioms grid_val

end P2775Temporal.Scan.TraceFinal
