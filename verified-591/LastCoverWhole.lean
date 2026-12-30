import LastCoverFront
namespace P2775Temporal.Scan.FinalIntegration.LastCover
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

open RushFrontSafe
def exitArgs (j : Job T W) (a : ForwardTables) (d : StageData) : List Obs :=
  let r := j.attempt d.1 d.2
  let ans := bestCost r.2
  let B := r.1
  let n := T.vertices.length
  [check 399 [ans,infCost] (decide (ans<infCost))] ++
  (if ans<infCost then [] else [check 399 [B,infCost] (decide (B=infCost))]) ++
  if ans<infCost ∨ B=infCost then
    [check 405 [ans,infCost] (decide (ans=infCost))] ++
      if ans=infCost then [⟨405,.leave,[-1]⟩] else [⟨405,.leave,[ans,a.D,ans+a.D]⟩]
  else
    [check 403 [B,n] (decide (B=n))] ++
    (if B=n then [] else [check 403 [B,n,6*n] (decide (B=6*n))] ++
      if B=6*n then [] else [check 403 [B,n,24*n] (decide (B<24*n))]) ++
    [⟨403,.store,[retryBudget n B]⟩]

def partSrc (j : Job T W) (a : ForwardTables) :=
  frontSrc a T.vertices.length (a.count targets 1) (a.count holes 1)

def startRound (j : Job T W) (a : ForwardTables) (d : StageData) : Reel :=
  see 365 .call [d.2] ++ keep (entry j a d) ++ see 366 .store [1]

def endRound (j : Job T W) (a : ForwardTables) (d : StageData) : Reel :=
  marks (exitArgs j a d) ++ keep (leave j d)

def passSrc (j : Job T W) (a : ForwardTables) (d : StageData) : Reel :=
  startRound j a d ++ (segments j a d).flatMap (partSrc j a) ++ endRound j a d

@[simp] theorem pass_view (j : Job T W) (a d) : view (passSrc j a d)=stageOps j a d := by
  simp only [passSrc,startRound,endRound,view_cat,view_keep,view_see,marks_view,view_many,
    List.nil_append,List.append_nil,partSrc,front_view,stageOps,front]

def inputArgs (I : InputTree) (W : World) : List Obs :=
  [⟨415,.store,[I.n,W.robot,I.t]⟩,check 415 [] true,⟨416,.enter,[I.n]⟩,
   ⟨417,.enter,[I.n]⟩,⟨418,.store,[0]⟩] ++
  (List.range I.n).flatMap (fun (i : Nat) =>
    [check 418 [i,I.n] true,⟨419,.store,[i,(W.holes i).toNat,(I.g i).length]⟩,
      ⟨420,.call,[i,(I.g i).length]⟩,⟨421,.fetch,[i]⟩] ++
    (I.g i).flatMap (fun (v : Nat) => [check 421 [] true,⟨421,.store,[v]⟩,⟨421,.step,[]⟩]) ++
    [check 421 [] false,⟨418,.step,[i,i+1]⟩]) ++
  [check 418 [I.n,I.n] false,⟨423,.enter,[]⟩,⟨102,.store,[I.n,W.robot,I.t,0,0]⟩,
   ⟨335,.fetch,[W.robot,(W.holes W.robot).toNat]⟩,check 335 [(W.holes W.robot).toNat] (!W.holes W.robot)]

def finalSrc (v : Int) (out : String) : Reel :=
  see 423 .leave [v] ++ test 424 [v,0] (decide (v<0)) ++
  (if v<0 then see 424 .call [] else see 425 .call [v]) ++
  keep [.output v out] ++ see 426 .leave []

noncomputable def beginSrc (I : InputTree) (W : World) : Reel :=
  marks (inputArgs I W) ++ keep (firstLog I W) ++
  test 338 [] ((line I W).all W.holes)

noncomputable def prepSrc (I : InputTree) (W : World) : Reel :=
  beginSrc I W ++ keep (setup I (line I W) W.holes) ++
  test 363 [I.n,80] (decide (80≤I.n)) ++ (if 80≤I.n then test 363 [0] true else []) ++
  see 363 .store [if 80≤I.n then I.n else infCost]

noncomputable def source (b : Board I W) (v : Int) (out : String) : Reel :=
  (if f : W.holes W.robot=true then
    if (line I W).all W.holes then beginSrc I W else
    if ne : W.robot≠I.t then
      prepSrc I W ++ (roundsUsed (b.job f ne)).flatMap (passSrc (b.job f ne) (I.tables (line I W) W.holes))
    else []
  else marks (inputArgs I W) ++ keep [.read "h[s]" W.robot 0]) ++ finalSrc v out

noncomputable def film (b : Board I W) (v : Int) (out : String) : Reel :=
  capacityPass dpStart (source b v out)

theorem source_view (b : Board I W) {es v out} (run : Executes b zeroed es v out) :
    view (source b v out)=es := by
  have h := RushFrontSafe.audit b run
  have done : view (finalSrc v out)=[.output v out] := by
    simp only [finalSrc,view_cat,view_keep,view_test,view_see,view_if,ite_self,List.nil_append,List.append_nil]
  rw [source,view_cat,done]
  unfold ForwardAudit at h
  split at h
  · rename_i f
    rw [dif_pos f]
    split at h
    · rename_i ok
      rw [if_pos ok,h.1]
      simp only [beginSrc,view_cat,view_keep,view_test,marks_view,List.nil_append,List.append_nil]
    · rename_i no
      obtain ⟨ne,_,full⟩ := h
      rw [if_neg no,dif_pos ne,full.1]
      simp only [prepSrc,beginSrc,view_cat,view_keep,view_many,pass_view,view_test,view_see,
        marks_view,view_if,view_nil,ite_self,List.nil_append,List.append_nil]
  · rename_i no
    obtain ⟨_,rfl,rfl⟩ := deterministic run (blocked b zeroed (Bool.eq_false_iff.mpr no))
    rw [dif_neg no,h.1,view_cat,marks_view,view_keep]; rfl

def Slice (l : Reel) (es : Log) (w : Reel) :=
  ∃ p q : Reel, l=p++w++q ∧ es=view p++view w++view q ∧
    capacityPass dpStart l=capacityPass dpStart p++
      capacityPass (replayCapacity (view p) dpStart) w++
      capacityPass (replayCapacity (view (p++w)) dpStart) q

theorem slice_of {l p q w : Reel} {es : Log} (h : view l=es) (e : l=p++w++q) :
    Slice l es w := by
  refine ⟨p,q,e,?_,?_⟩
  · rw [← h,e,view_cat,view_cat]
  · rw [e,cap_cut,cap_cut dpStart p]

def AllParts (b : Board I W) (es : Log) (v : Int) (out : String) :=
  ∀ f : W.holes W.robot=true, (line I W).all W.holes=false →
    ∃ ne : W.robot≠I.t,
    let j := b.job f ne
    let a := I.tables (line I W) W.holes
    ∀ ds d tail p t q, roundsUsed j=ds++d::tail → segments j a d=p++t::q →
      let prelude := prepSrc I W++ds.flatMap (passSrc j a)++startRound j a d++p.flatMap (partSrc j a)
      let post := q.flatMap (partSrc j a)++endRound j a d++tail.flatMap (passSrc j a)++finalSrc v out
      source b v out=prelude++partSrc j a t++post ∧
      Slice (source b v out) es (partSrc j a t) ∧
      FinalRushExpr.Control I W t ∧
      PartSafe a I.tree.vertices.length (a.count targets 1) (a.count holes 1) t ∧
      LayerRun a I.tree.vertices.length (a.count targets 1) (a.count holes 1) t ∧
      ∀ idx k r x z, Op.add idx k r x z ∈ view (partSrc j a t) →
        ∃ u, z=some u ∧ (rowSrc r k x).2=some u ∧ SlotUpdate r k x u

theorem parts (b : Board I W) {es v out} (run : Executes b zeroed es v out) :
    AllParts b es v out := by
  intro f bad
  obtain ⟨ne,h⟩ := FinalRushExpr.every_round b run f bad
  refine ⟨ne,?_⟩
  intro j a ds d tail p t q rd cut prelude post
  have e : source b v out=prelude++partSrc j a t++post := by
    rw [source,dif_pos f,if_neg (by rw [bad]; decide),dif_pos ne]
    change (prepSrc I W++(roundsUsed j).flatMap (passSrc j a))++finalSrc v out=_
    rw [rd,List.flatMap_append,List.flatMap_cons,passSrc,cut]
    simp only [prelude,post,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  have m : t∈segments j a d := by rw [cut]; simp
  obtain ⟨ctl,safe,steps⟩ := (h ds d tail rd).2.2.2.2 t m
  refine ⟨e,slice_of (source_view b run) e,ctl,safe,steps,?_⟩
  intro idx k r x z mem
  rw [partSrc,front_view] at mem
  have good := safe.2.2.2.2.2.2.2.2.2 _ (List.mem_filter.mpr ⟨mem,rfl⟩)
  obtain ⟨u,hz,ha,su⟩ := good.2.2
  exact ⟨u,hz,(row_value ..).trans ha,su⟩

theorem verified (b : Board I W) :
    ∃ es v out, Executes b zeroed es v out ∧ view (film b v out)=es ∧
      AllParts b es v out ∧ FinalRushExpr.Whole b es ∧ FinalRushExpr.ByPosition b es ∧
      FinalRushExpr.EveryRound b es v out ∧ FileSafe b es v out ∧ Safety b ∧
      b.finalCode zeroed=some v ∧ v=returnCode b.numeric ∧
      (∀ B, I.within W B ↔ ∃ c : Nat, v=(c:Int) ∧ c≤B) ∧ (v= -1 ↔ ∀ B, ¬I.within W B) := by
  obtain ⟨es,v,out,run,_,_,_,_,_,fs,whole,pos,round,_,code,num,opt,no,safe,_⟩ :=
    verified_final_parallel b
  exact ⟨es,v,out,run,(cap_view ..).trans (source_view b run),parts b run,whole,pos,round,
    fs,safe,code,num,opt,no⟩

#print axioms pass_view
#print axioms source_view
#print axioms slice_of
#print axioms parts
#print axioms verified
end P2775Temporal.Scan.FinalIntegration.LastCover
