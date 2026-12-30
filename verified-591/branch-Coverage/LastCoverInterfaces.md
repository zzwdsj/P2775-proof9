# LastCover theorem interfaces

All declarations are in P2775Temporal.Scan.FinalIntegration.LastCover. The implicit section variables are I : InputTree, T : RootedTree, W : World and a : ForwardTables. Namespace openings are as in each named file.

## LastCoverTrace.lean

```lean
@[simp] theorem view_cat {α} (x y : Film α) : view (x++y)=view x++view y

@[simp] theorem view_many {α β} (l : List β) (f : β → Film α) :
    view (l.flatMap f)=l.flatMap fun z => view (f z)

@[simp] theorem view_see {α} (i k xs) : view (see (α:=α) i k xs)=[]

@[simp] theorem view_test {α} (i xs p) : view (test (α:=α) i xs p)=[]

@[simp] theorem view_keep {α} (l : List α) : view (keep l)=l

@[simp] theorem view_log (l) : view (logAt l)=notes l

@[simp] theorem view_store (x) : view (storeAt x)=[.store x]

@[simp] theorem view_nil {α} : view ([] : Film α)=[]

@[simp] theorem view_if {α} (p : Prop) [Decidable p] (x y : Film α) :
    view (if p then x else y)=if p then view x else view y

@[simp] theorem counted {α} (i lo hi) (body : Nat → Film α) :
    view (countUp i lo hi body) =
      (List.range' lo.toNat (hi+1-lo).toNat).flatMap (fun x => view (body x))

theorem count_spec (lo hi : Int) (nonneg : 0≤lo) :
    (∀ x : Nat, x∈List.range' lo.toNat (hi+1-lo).toNat ↔ lo≤x ∧ (x:Int)≤hi) ∧
    lo+(hi+1-lo).toNat=max lo (hi+1) ∧
    decide (lo+(hi+1-lo).toNat≤hi)=false

@[simp] theorem zero_counted {α} (i hi) (body : Nat → Film α) :
    view (fromZero i hi body)=(List.range (hi+1)).flatMap fun x => view (body x)

@[simp] theorem each_view {α β} (i) (l : List β) (body : β → Film α) :
    view (each i l body)=l.flatMap fun x => view (body x)

@[simp] theorem marks_view {α} (xs : List Obs) : view (marks (α:=α) xs)=[]

theorem break_view (i tag hi) (probe : Nat → TraceFinal.Run Bool)
    (detail : Nat → List Obs) (body : Nat → Scene) (xs : List Nat) :
    view (untilBreak i tag hi probe (fun x => marks (detail x)) body xs)=
      loop tag probe (fun x => view (body x)) xs
```

## LastCoverStation.lean

```lean
theorem station_projection (r : Layer) (T H : Nat) (L : Calls) :
    view (stationSource r T H L)=stationCode r T H L

theorem station_calls {n i : Nat} {rs : List Layer} (r : Layer) (L : Calls)
    (u : Located a n (i+1) rs) :
    commits (view (stationSource r (a.count targets (i+1)) (a.count holes (i+1)) L))=
      cppStation r rs L

theorem y_break (k T s y : Nat) (b : Nat → Scene) (tail : List Nat) (h : T<k+y) :
    untilBreak 275 "y<=cnt" (1+s) (yProbe k T) (fun z => marks (yDetails k T z)) b (y::tail)=
    test 275 [y,↑(1+s:Nat)] (decide (y≤1+s)) ++ marks (yDetails k T y) ++
    logAt (.test "y<=cnt" true::(yProbe k T y).1) ++ see 275 .jump [y]
```

## LastCoverRow.lean

```lean
@[simp] theorem then_value {α β} (q : Eval α) (f : α → Eval β) :
    (thenDo q f).2=q.2.bind (fun z => (f z).2)

@[simp] theorem before_value {α} (l : List Obs) (v : Eval α) :
    (before l v).2=v.2

@[simp] theorem seek_value (site after) (v : Phys.Mem) (a i n : Nat) :
    (seekSrc site after v a i n).2=seek v a i n

@[simp] theorem pack_value (k m : Nat) (x : Label) (n i j p0 : Nat) (v : Phys.Mem) :
    (packSrc k m x n i j p0 v).2=compact k m x n i j v

@[simp] theorem shift_value (v : Phys.Mem) (p i n : Nat) :
    (shiftSrc v p i n).2=Phys.shift v i n

@[simp] theorem insert_value (v : Phys.Mem) (j p : Nat) (x : Label) :
    (insertSrc v j p x).2=insertAt v j p x

theorem row_value (r : Row) (k : Nat) (x : Label) :
    (rowSrc r k x).2=Phys.add r k x
```

## LastCoverLive.lean

```lean
theorem guard_skip (i a j B x) (h : infCost≤B) :
    gateArgs i a j B x=[check i [B,infCost] false] ∧
    gate a j B x=([.test "budget<INF" false],true)

@[simp] theorem push_view (K H s x) :
    view (pushSrc K H s x)=(TraceFinal.push zeroed K H s x).1

@[simp] theorem save_view (a K H j B x s) :
    view (saveSrc a K H j B x s)=(maybeSave a zeroed K H j B x s).1

theorem execute_view (a K H j B) (xs : Scene) (s : Option LiveRows) :
    let q := execute a K H j B xs s
    (view q.1,q.2)=interpret a zeroed K H j B (view xs) s

theorem execute_cut (a K H j B) (p q : Scene) (s : Option LiveRows) :
    let z := execute a K H j B p s
    let u := execute a K H j B q z.2
    execute a K H j B (p++q) s=(z.1++u.1,u.2)

theorem store_cut (a K H j B) (p q : Scene) (x : Item) (s : Option LiveRows) :
    let z := execute a K H j B p s
    z.2=(commits (view p)).foldl (pushChecked zeroed K H (atGuard a j B)) s ∧
    (execute a K H j B (p++storeAt x++q) s).1=
      z.1++saveSrc a K H j B x z.2++
        (execute a K H j B q (maybeSave a zeroed K H j B x z.2).2).1
```

## LastCoverAdvance.lean

```lean
@[simp] theorem emit_view (row n k l) : view (emitSrc row n k l)=emitOps row n (Phys.pack k l)

@[simp] theorem drain_view (K H buf i n loc ks) :
    view (drainSrc K H buf i n loc ks)=(TraceFinal.drain K H buf i n loc ks).1

@[simp] theorem advance_view (K H old s) :
    view (advanceSrc K H old s)=(TraceFinal.advance K H old s).1

theorem cap_view (c : TraceFinal.Caps) (l : Reel) : view (capacityPass c l)=view l

theorem cap_cut (c : TraceFinal.Caps) (x y : Reel) :
    capacityPass c (x++y)=capacityPass c x++capacityPass (replayCapacity (view x) c) y

@[simp] theorem prefix_view (name l) : view (prefixSrc name l)=prefixOps name l

theorem batch_view (K H old : Nat) (q : Reel × Option LiveRows) :
    view (finishBatch K H old q)=
    (bindRun (view q.1,q.2) (TraceFinal.advance K H old)).1

theorem station_run (a K H i B r L) :
    view (stationRun a K H i B r L)=(station a zeroed K H i B r blank.loc L).1
```

## LastCoverCorridor.lean

```lean
@[simp] theorem y_view (a K H j B lim y xs s) :
    view (ySrc a K H j B lim y xs s)=(ys a zeroed K H j B y xs s).1

@[simp] theorem modes_view (a K H i n j B T F on cs c xs s) :
    view (modesSrc a K H i n j B T F on cs c xs s)=
      (modes a zeroed K H i n j B T F on cs c xs s).1

theorem chain_view (a K H i n B cs L) :
    view (chainSrc a K H i n B cs L)=(chain a zeroed K H i n B cs blank.loc L).1
```

## LastCoverFront.lean

```lean
@[simp] theorem final_view (r B ans L) : view (finalRows r B ans L)=(terminal r B ans L).1

@[simp] theorem front_view (a n K H t) :
    view (frontSrc a n K H t)=expand a zeroed n K H t
```

## LastCoverWhole.lean

```lean
@[simp] theorem pass_view (j : Job T W) (a d) : view (passSrc j a d)=stageOps j a d

theorem source_view (b : Board I W) {es v out} (run : Executes b zeroed es v out) :
    view (source b v out)=es

theorem slice_of {l p q w : Reel} {es : Log} (h : view l=es) (e : l=p++w++q) :
    Slice l es w

theorem parts (b : Board I W) {es v out} (run : Executes b zeroed es v out) :
    AllParts b es v out

theorem verified (b : Board I W) :
    ∃ es v out, Executes b zeroed es v out ∧ view (film b v out)=es ∧
      AllParts b es v out ∧ FinalRushExpr.Whole b es ∧ FinalRushExpr.ByPosition b es ∧
      FinalRushExpr.EveryRound b es v out ∧ FileSafe b es v out ∧ Safety b ∧
      b.finalCode zeroed=some v ∧ v=returnCode b.numeric ∧
      (∀ B, I.within W B ↔ ∃ c : Nat, v=(c:Int) ∧ c≤B) ∧ (v= -1 ↔ ∀ B, ¬I.within W B)
```

## LastCoverGap.lean

```lean
theorem no_collect_line (g : Nat → List Nat) (A : Holes) (k u p d i z : Nat) :
    Op.read "line" i z ∉ TraceFinal.collect g A k u p d

theorem no_current_line (I : InputTree) (l : List Nat) (A : Holes) (i z : Nat) :
    Op.read "line" i z ∉ sideOps I l A i

theorem setup_gap (b : Board I W) {es v out} (run : Executes b zeroed es v out)
    (f : W.holes W.robot=true) (bad : (line I W).all W.holes=false) :
    let l := line I W
    let D := (tab I W).D
    let u := listLine l D
    let block := sideOps I l W.holes D
    Index D l.length ∧ Index u I.n ∧ l[D]?=some u ∧
    (∃ suffix : Log, es=firstLog I W++
      [.vector "side" (.make (D+1)),.vector "tasks" (.make (D+2)),
       .vector "holes" (.make (D+2))]++block++suffix) ∧
    Op.read "line" D u ∉ block ∧ extra (keep block)=[]
```
