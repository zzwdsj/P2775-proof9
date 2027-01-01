import AFPhysicalCorridor
namespace AFPhysicalTerminal
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
abbrev State:=P2775Temporal.AFBridge.State
abbrev Run:=P2775Temporal.AFBridge.Run
abbrev out:=P2775Temporal.AFBridge.out
def finishM (r:Layer) (v:State):Int:=v.b+1-v.a-r.realHole.toNat
def finishOK (r:Layer) (v:State):Prop:=
  Valid v∧v.l=0∧v.a≤1∧0≤finishM r v∧finishM r v≤r.side.length
def finishFee (r:Layer) (v:State):Int:=(r.side.take (finishM r v).toNat).sum

theorem terminal_exact (r:Layer) (v:State) (h:r.terminal=true) (c:Int):
   Run v [r] c↔finishOK r v∧c=finishFee r v:=by
  constructor
  · intro run
    cases run with
    | @cons _ _ p x _ n leg tail=>
      cases tail with
      | nil done=>
        have hv:=leg.valid
        obtain ⟨hz,hy⟩:=leg.last h
        have hx:=leg.available
        have hx1:=leg.use
        have hcap:=leg.capacity
        have hnx:=leg.nonneg
        unfold Finished P2775Temporal.AFBridge.out at done
        simp only [hz,hy,Int.natCast_zero,Int.add_zero,Int.sub_zero,show ¬(0:Nat)=1 by decide,if_false] at done
        have z:balance r v p x=0:=by
          have a:=done.1
          have b:=done.2.2
          simp [Int.max_def] at a b
          repeat' first | omega | split at a | split at b
        have hxv:x=v.a:=by
          have a:=done.1
          simp [z] at a
          omega
        have mv:(p.m:Int)=finishM r v:=by
          unfold balance at z
          unfold finishM
          simp [hz] at z
          omega
        have mnat:(finishM r v).toNat=p.m:=by omega
        refine ⟨⟨hv,by omega,by omega,by omega,by omega⟩,?_⟩
        have cz:P2775Temporal.AFBridge.cut (P2775Temporal.AFBridge.out r v p x)=0:=by
          unfold P2775Temporal.AFBridge.cut P2775Temporal.AFBridge.out
          simp only [hz,hy,z,Int.natCast_zero,Int.neg_zero,Int.max_self]
          omega
        simp [finishFee,mnat,fee,hz,hy,cz]
  · rintro ⟨⟨hv,hl,ha,hm,hcap⟩,rfl⟩
    let p:Pick:=⟨0,(finishM r v).toNat,0,0,0⟩
    have hm':(p.m:Int)=finishM r v:=by dsimp [p];omega
    have hleg:LegalAF r v p v.a:=by
      refine ⟨hv,rfl,?_,by simp [p],by simp [p],by simp [p],hv.1,by omega,?_,by simp [p]⟩
      · omega
      · simpa [p] using ha
    have bal:balance r v p v.a=0:=by
      unfold balance finishM at *
      change (r.realHole.toNat:Int)+p.m-1-0+v.a-v.b=0
      omega
    have fin:Finished (out r v p v.a):=by
      change Finished (P2775Temporal.AFBridge.out r v p v.a)
      unfold Finished P2775Temporal.AFBridge.out
      rw [bal]
      simp [p,hl]
    have rr:=Run.cons hleg (Run.nil fin)
    have cz:P2775Temporal.AFBridge.cut (P2775Temporal.AFBridge.out r v p v.a)=0:=by
      unfold P2775Temporal.AFBridge.cut
      obtain ⟨a,l,b⟩:=fin
      rw [a,l,b]
      omega
    simpa [finishFee,fee,p,cz] using rr
#print axioms terminal_exact
end AFPhysicalTerminal
