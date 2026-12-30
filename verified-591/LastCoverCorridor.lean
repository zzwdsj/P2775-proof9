import LastCoverAdvance
namespace P2775Temporal.Scan.FinalIntegration.LastCover
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- yAt contains even the candidate at which the lower-bound test breaks.
-- The first gate is outside save. A successful one reaches a second gate.
def ySrc (a : ForwardTables) (K H j B : Nat) (lim : Int) :
    Nat → Calls → Option LiveRows → Reel
  | y,[],_ => test 326 [y,lim] (decide ((y:Int)≤lim)) ++ keep [.test "y<=lim" false]
  | y,x::xs,s =>
    let g := gate a j B x
    let e : Log := [.test "y<=lim" true,.calc "val" [y,(y:Int)-1,(y:Int)*(y-1:Int),
      y*(y-1)/2,x.2]] ++ g.1
    let k := x.1.a+x.1.l
    test 326 [y,lim] (decide ((y:Int)≤lim)) ++
    see 327 .arithmetic [y,(y:Int)-1,(y:Int)*(y-1:Int),y*(y-1)/2,x.2] ++
    marks (gateArgs 328 a j B x) ++ keep e ++
    if g.2 then
      see 329 .call [j,x.1.a,(k:Int)-y,y,k,x.1.b,x.1.need.toNat,x.2] ++
      saveSrc a K H j B x s ++ see 326 .step [y,y+1] ++
      ySrc a K H j B lim (y+1) xs (maybeSave a zeroed K H j B x s).2
    else see 328 .jump [y]

@[simp] theorem y_view (a K H j B lim y xs s) :
    view (ySrc a K H j B lim y xs s)=(ys a zeroed K H j B y xs s).1 := by
  induction xs generalizing s y with
  | nil => rfl
  | cons x xs ih =>
    cases s <;> rw [ySrc,ys.eq_def] <;>
      simp only [view_cat,view_test,view_see,marks_view,view_keep,view_if,save_view,ih,
        List.nil_append,List.append_nil,maybeSave] <;> split <;> simp only [pre,List.append_assoc,List.append_nil]

def walkArgs (i first : Nat) (t : EntryState) (g : Bool) :
    Nat → List Layer → Int → Int → List Obs
  | u,[],_,_ => [check 316 [u,u] false]
  | u,[_],_,_ => [check 316 [u,u] false]
  | u,r::r'::rs,q,w =>
    let c := cppCenter u first t g r
    let d := cppDelta i u first t g r
    let z := q+d
    [check 316 [u,u+rs.length+1] true,⟨317,.fetch,[u,r.realHole.toNat]⟩] ++
    centerTests 317 r t ++ [check 317 [g.toNat] g] ++
    (if g then [check 317 [u,first] (decide (u=first))] else []) ++
    [⟨317,.arithmetic,[c]⟩,check 318 [(u:Int)-i,t.a] (decide (u-i<t.a)),
     ⟨318,.arithmetic,[q,c,c-1,u,i,(u:Int)-i,d,z]⟩,
     ⟨319,.arithmetic,[w,z,z.natAbs,w+z.natAbs]⟩,⟨316,.step,[u,u+1]⟩] ++
    walkArgs i first t g (u+1) (r'::rs) z (w+z.natAbs)

def giveGuard (i : Nat) (cs : List Layer) (t : EntryState) (g : Nat) : List Obs :=
  let first := cppFirst i cs
  let m := (t.need && decide (first<i+cs.length)).toNat
  [check 307 [t.need.toNat] t.need] ++
  (if t.need then [check 307 [first,i+cs.length-1] (decide (first<i+cs.length))] else []) ++
  [check 307 [g,m] (decide (g≤m))]

def modeArgs (i n T F : Nat) (cs : List Layer) (on : Bool) (c : FriendCache)
    (x : Request) (w : Int) : List Obs :=
  let t := x.1.1
  let g := x.2.toNat
  let r := cs.length
  let u := cppExit i cs t x.2
  let z := min t.a (r-1)
  let first := cppFirst i cs
  let a0 := t.b+cppSum cs
  let a1 := a0+cppBonus i t cs
  let h := (t.need.toNat+g)*(r+1)
  let o := (h+min t.a r)*(2*n+1)
  let id := slot n cs x
  let old := if on then c id else -1
  let lim := min (r:Int) ((T:Int)-u.a-u.l-max 0 u.b)
  let v := x.1.2+g*(first-1)
  let b := v+t.l*(r-1)
  let p := b+z*t.a
  let cost := p-z*(z+1)/2
  (if x.2 then [] else [check 307 [] true,⟨307,.fetch,[t.a,t.l,t.b,t.need.toNat,x.1.2]⟩,
    ⟨307,.store,[0]⟩]) ++ giveGuard i cs t g ++
  [⟨308,.arithmetic,[t.a,r,(t.a:Int)-r,u.a,t.b,cppSum cs,a0]⟩,
    check 308 [i,1] (decide (i=1))] ++
  (if i=1 then [check 308 [t.need.toNat] t.need] ++
    (if t.need then [⟨308,.fetch,[i,((cs.head?.map Layer.realHole).getD false).toNat]⟩] else [])
    else []) ++
  [⟨308,.arithmetic,[cppBonus i t cs,a1,g,a1-g,a1-g-r,min t.a r,u.b]⟩,
   ⟨309,.arithmetic,[t.a,r,r-1,z]⟩,
   ⟨310,.arithmetic,[first,first-1,g,g*(first-1),x.1.2,v,r,r-1,t.l,t.l*(r-1),b,
     z,t.a,z*t.a,p,z+1,z*(z+1),z*(z+1)/2,cost]⟩,
   ⟨311,.arithmetic,[t.need.toNat,g,t.need.toNat+g,r+1,h,min t.a r,h+min t.a r,2*n+1,
     o,t.b,(o:Int)+t.b,n,(o:Int)+t.b+n,id]⟩,check 312 [] (!on)] ++
  (if on then [⟨312,.fetch,[id,old]⟩] else []) ++ [check 313 [old,0] (decide (old<0))] ++
  (if old<0 then [⟨314,.store,[0]⟩,⟨315,.store,[t.b]⟩,⟨316,.store,[i]⟩] ++
    walkArgs i first t x.2 i cs t.b 0 ++ [check 321 [] on] ++
    (if on then [⟨321,.store,[id,w]⟩] else []) else []) ++
  [⟨323,.arithmetic,[cost,w,(cost:Int)+w]⟩,⟨324,.fetch,[i+r,T]⟩,
   ⟨324,.arithmetic,[T,u.a,(T:Int)-u.a,u.l,(T:Int)-u.a-u.l,u.b,max 0 u.b,
      (T:Int)-u.a-u.l-max 0 u.b,r,lim]⟩,
   ⟨325,.arithmetic,[u.b,-u.b,max 0 (-u.b),t.need.toNat,max 0 (-u.b)+t.need.toNat,g,
     max 0 (-u.b)+t.need.toNat-g]⟩,⟨325,.fetch,[i+r,F]⟩,
   check 325 [max 0 (-u.b)+u.need.toNat,F] (decide (max 0 (-u.b)+u.need.toNat>(F:Int)))]

def modesSrc (a : ForwardTables) (K H i n j B T F : Nat) (on : Bool) (cs : List Layer) :
    FriendCache → List Request → Option LiveRows → Reel
  | _,[],_ => test 307 [] false
  | c,x::xs,s =>
    let z := cppRead on i n cs x c
    let u := cppExit i cs x.1.1 x.2
    let lim := min (cs.length:Int) ((T:Int)-u.a-u.l-max 0 u.b)
    let fail := max 0 (-u.b)+u.need.toNat>(F:Int)
    let l := yAt i T F cs (x,z.1)
    let q := if fail then ([],s) else ys a zeroed K H j B 0 l s
    let g := x.2.toNat+1
    marks (modeArgs i n T F cs on c x z.1) ++ keep (modeOps i n T F cs on c x z.1) ++
    (if fail then see 325 .jump [] else see 326 .store [0] ++ ySrc a K H j B lim 0 l s) ++
    see 307 .step [x.2.toNat,g] ++
    (if g=(cppGives i cs x.1.1).length then
      marks (giveGuard i cs x.1.1 g) ++ see 307 .step [] else []) ++
    modesSrc a K H i n j B T F on cs z.2 xs q.2

@[simp] theorem modes_view (a K H i n j B T F on cs c xs s) :
    view (modesSrc a K H i n j B T F on cs c xs s)=
      (modes a zeroed K H i n j B T F on cs c xs s).1 := by
  induction xs generalizing c s with
  | nil => rfl
  | cons x xs ih =>
    rw [modesSrc,modes]
    simp only [view_cat,view_test,view_see,marks_view,view_keep,view_if,view_nil,
      List.nil_append,List.append_nil,ite_self,y_view,ih,pre,apply_ite Prod.fst]
    <;> rfl

def firstArgs (j : Nat) : Nat → List Layer → List Obs
  | h,[] => [check 299 [h,j] false]
  | h,r::rs => [check 299 [h,j] true,⟨299,.fetch,[h,r.realHole.toNat]⟩,
      check 299 [r.realHole.toNat] (!r.realHole)] ++
    if r.realHole then [] else ⟨299,.step,[h,h+1]⟩::firstArgs j (h+1) rs

def chainSrc (a : ForwardTables) (K H i n B : Nat) (cs : List Layer) (L : Calls) : Reel :=
  let j := i+cs.length-1
  let on := decide (8≤cs.length ∧ 64≤L.length)
  let len := 3*(cs.length+1)*(2*n+1)
  let T := a.count targets (j+1)
  let F := a.count holes (j+1)
  let initial := some (liveStart zeroed blank.loc)
  let q := modes a zeroed K H i n j B T F on cs (fun _ => -1) (cppQueries i cs L) initial
  let l := modesSrc a K H i n j B T F on cs (fun _ => -1) (cppQueries i cs L) initial
  see 298 .arithmetic [i,j,(j:Int)-i,cs.length] ++ marks (firstArgs j i cs) ++ keep (firstOps i cs) ++
  see 300 .store [0] ++
  marks ((List.range cs.length).flatMap fun (k : Nat) =>
    let s := cppSum (cs.take k)
    let v := ((cs[k]?.map Layer.realHole).getD false).toNat
    [check 301 [i+k,j] true,⟨301,.fetch,[i+k,v]⟩,⟨301,.arithmetic,[s,v,s+v]⟩,
     ⟨301,.step,[i+k,i+k+1]⟩]) ++
  test 301 [j+1,j] false ++ keep (cs.map fun r => Op.read "h[line]" r.idx r.realHole.toNat) ++
  see 304 .arithmetic [n,2*n,2*n+1] ++ see 305 .enter [] ++
  test 306 [cs.length,8] (decide (8≤cs.length)) ++
  keep [.calc "sum stride" [cppSum cs,2*n+1],.test "r>=8" (decide (8≤cs.length))] ++
  (if 8≤cs.length then test 306 [L.length,64] on ++ keep [.test "cur.size>=64" on] else []) ++
  (if on then see 306 .call [cs.length+1,3*(cs.length+1),2*n+1,len,-1] ++
    keep [.vector "cache" (.make len)] else []) ++
  finishBatch K H L.length (l,q.2) ++ see 333 .leave [] ++ keep [.vector "cache" .drop]

theorem chain_view (a K H i n B cs L) :
    view (chainSrc a K H i n B cs L)=(chain a zeroed K H i n B cs blank.loc L).1 := by
  simp only [chainSrc,chain,view_cat,view_see,view_test,view_keep,marks_view,view_if,view_nil,
    List.nil_append,List.append_nil,batch_view,modes_view]
  <;> rfl

#print axioms y_view
#print axioms modes_view
#print axioms chain_view
end P2775Temporal.Scan.FinalIntegration.LastCover
