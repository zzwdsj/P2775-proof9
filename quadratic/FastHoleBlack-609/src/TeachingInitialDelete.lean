import TeachingInitialFront
namespace TeachingInitialDelete
open P2775Temporal P2775Tree P2775Staged P2775Concrete P2775Matching
open P2775Temporal.AFBridge
open TeachingOffer TeachingInitialFront

def payer (q:Spec) (I J:Nat):Nat:=if 0<immediate q I J then 1 else 0
def debt (q:Spec) (I J:Nat):Nat:=1-payer q I J
def unlocked (q:Spec) (I J h:Nat):Nat:=immediate q I J+locks q J h-payer q I J
def reb (q:Spec) (I J:Nat):Int:=if q.D<2∧0<immediate q I J then 1 else 0
def parkedPrice (q:Spec) (I J h y:Nat):Int:=price q I J h+3-2*reb q I J+y

def parkedTotal (q:Spec) (I J h y center f:Nat):Int:=
  parkedPrice q I J h y+unlocked q I J h+y+center+debt q I J+f
def normalTotal (q:Spec) (I J h center f:Nat):Int:=
  price q I J h+immediate q I J+locks q J h+center+f

theorem rebate_range (q:Spec) (I J:Nat):0≤reb q I J∧reb q I J≤1:=by
  unfold reb;split <;> omega

-- Source counts and the original real front matching are transformed
-- simultaneously. Rear preparation itself is preserved by Good.
-- This covers all four entry formula classes, for which no low-lock
-- first station can be strictly optimal in the quote+FrontCost model.
theorem delete_low_initial {T:RootedTree} {s:Nat} {B:Holes} {Q:List ParkEntry}
    {q:Spec} {I J h y center f:Nat}
    (g:Good q I J h) (low:locks q J h≤1) (yh:y≤1)
    (front:FrontCost T s Q B (unlocked q I J h) (y+center) (debt q I J) f):
    ∃ I' J' h' f', Good q I' J' h' ∧
      FrontCost T s Q B (immediate q I' J') (locks q J' h'+center) 0 f' ∧
      normalTotal q I' J' h' center f'+2≤parkedTotal q I J h y center f:=by
  have rb:=rebate_range q I J
  by_cases ap:0<immediate q I J
  · have pay:payer q I J=1:=if_pos ap
    have db:debt q I J=0:=by simp [debt,pay]
    have un:unlocked q I J h=immediate q I J+locks q J h-1:=by simp [unlocked,pay]
    by_cases L:locks q J h=0
    · have un0:unlocked q I J h=immediate q I J-1:=by rw [un,L];simp
      by_cases yy:y=0
      · obtain ⟨I',gg,ai,c⟩:=cancel_one_immediate g ap
        have ff:FrontCost T s Q B (immediate q I' J) (locks q J h+center) 0 f:=by
          rw [db,un0,yy,Nat.zero_add] at front
          have a:immediate q I' J=immediate q I J-1:=by omega
          rw [a,L,Nat.zero_add];exact front
        refine ⟨I',J,h,f,gg,ff,?_⟩
        unfold normalTotal parkedTotal parkedPrice
        rw [db,un0,yy,L]
        simp only [Int.natCast_zero];omega
      · have y1:y=1:=by omega
        have ff:FrontCost T s Q B (immediate q I J-1+1) center 0 f:=by
          apply move_locked_cost (l:=center)
          rw [db,un0,y1] at front
          simpa [Nat.add_comm] using front
        have ae:immediate q I J-1+1=immediate q I J:=by omega
        rw [ae] at ff
        refine ⟨I,J,h,f,g,by simpa [L] using ff,?_⟩
        unfold normalTotal parkedTotal parkedPrice
        rw [db,un0,y1,L]
        simp only [Int.natCast_zero,Int.natCast_one];omega
    · have l1:locks q J h=1:=by omega
      have un1:unlocked q I J h=immediate q I J:=by rw [un,l1];omega
      by_cases yy:y=0
      · obtain ⟨I',J',h',gg,ai,ll,c⟩:=cancel_one_lock g (by omega)
        have l0:locks q J' h'=0:=by omega
        have ff:FrontCost T s Q B (immediate q I' J') (locks q J' h'+center) 0 f:=by
          rw [db,un1,yy,Nat.zero_add] at front
          simpa [ai,l0] using front
        refine ⟨I',J',h',f,gg,ff,?_⟩
        unfold normalTotal parkedTotal parkedPrice
        rw [db,un1,yy,l0];simp only [Int.natCast_zero];omega
      · have y1:y=1:=by omega
        refine ⟨I,J,h,f,g,?_,?_⟩
        · rw [db,un1,y1] at front
          simpa [l1] using front
        · unfold normalTotal parkedTotal parkedPrice
          rw [db,un1,y1,l1];simp only [Int.natCast_zero,Int.natCast_one];omega
  · have az:immediate q I J=0:=by omega
    have pay:payer q I J=0:=if_neg ap
    have db:debt q I J=1:=by simp [debt,pay]
    have un:unlocked q I J h=locks q J h:=by simp [unlocked,pay,az]
    have rb0:reb q I J=0:=by simp [reb,ap]
    by_cases L:locks q J h=0
    · have un0:unlocked q I J h=0:=un.trans L
      by_cases yy:y=0
      · rw [db,un0,yy,Nat.zero_add] at front
        obtain ⟨f',le,ff⟩:=remove_lender_cost (b:=0) front
        refine ⟨I,J,h,f',g,by simpa [az,L] using ff,?_⟩
        unfold normalTotal parkedTotal parkedPrice
        rw [az,L,db,un0,yy,rb0];simp only [Int.natCast_zero,Int.natCast_one];omega
      · have y1:y=1:=by omega
        rw [db,un0,y1] at front
        have ff:FrontCost T s Q B 0 (center+1) (0+1) f:=by simpa [Nat.add_comm] using front
        obtain ⟨f',le,ff⟩:=pay_locked_cost ff
        refine ⟨I,J,h,f',g,by simpa [az,L] using ff,?_⟩
        unfold normalTotal parkedTotal parkedPrice
        rw [az,L,db,un0,y1,rb0];simp only [Int.natCast_zero,Int.natCast_one];omega
    · have l1:locks q J h=1:=by omega
      have un1:unlocked q I J h=1:=un.trans l1
      by_cases yy:y=0
      · obtain ⟨I',J',h',gg,ai,ll,c⟩:=cancel_one_lock g (by omega)
        have l0:locks q J' h'=0:=by omega
        have a0:immediate q I' J'=0:=ai.trans az
        rw [db,un1,yy,Nat.zero_add] at front
        obtain ⟨f',le,ff⟩:=pay_open_cost (a:=0) (b:=0) front
        refine ⟨I',J',h',f',gg,by simpa [a0,l0] using ff,?_⟩
        unfold normalTotal parkedTotal parkedPrice
        rw [a0,l0,db,un1,yy,rb0];simp only [Int.natCast_zero,Int.natCast_one];omega
      · have y1:y=1:=by omega
        rw [db,un1,y1] at front
        obtain ⟨f',le,ff⟩:=pay_open_cost (a:=0) (b:=0) front
        refine ⟨I,J,h,f',g,by simpa [az,l1] using ff,?_⟩
        unfold normalTotal parkedTotal parkedPrice
        rw [az,l1,db,un1,y1,rb0];simp only [Int.natCast_zero,Int.natCast_one];omega

#print axioms rebate_range
#print axioms delete_low_initial
end TeachingInitialDelete
