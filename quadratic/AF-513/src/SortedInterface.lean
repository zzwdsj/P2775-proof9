import StockRows
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}
variable {R U K I F : List Wire} {D : Holes}

theorem Ticket.valid {need d H} (t : Ticket T s A need d y H n)
    (va : ValidHoles T.cutTree A) : ValidHoles T.cutTree H := by
  cases t with
  | plain e _ =>
    cases e with
    | direct => exact va
    | child _ _ b => exact b.valid
    | probe _ _ _ _ b => exact b.valid
    | deep _ _ _ b => exact b.valid
  | probe _ _ _ _ b => exact b.valid

-- Only the two prefix lengths grow. The rear pairing itself stays local.
def PrefixCost (T : RootedTree) (y s h : Nat) (P : List ParkEntry) (A : Holes)
    (a l c p : Nat) :=
  ∃ R i,
    let u := pickStock T y s h P A R true a
    let t := pickStock T y s h P A R false l
    RearPlan T y h P A R u t i ∧ u.length=a ∧ t.length=l ∧ i.length=c ∧
      rearPrice T s R u t i=p

theorem RearCost.prefixes {l c p} (g : RearCost T y s h P A a l c p)
    (ax : Axis T y s h) (pk : Good T y P) (va : ValidHoles T.cutTree A) :
    ∃ q, PrefixCost T y s h P A a l c q ∧ q≤p := by
  obtain ⟨R,u,k,i,r,rfl,rfl,rfl,rfl⟩ := g
  obtain ⟨m,le,lt,price⟩ := r.sorted ax pk va
  exact ⟨_,⟨R,i,m,le,lt,rfl,rfl⟩,price⟩

theorem PrefixCost.real {l c p} (g : PrefixCost T y s h P A a l c p) :
    RearCost T y s h P A a l c p := by
  obtain ⟨R,i,r,le,lt,n,eq⟩ := g
  exact ⟨R,_,_,i,r,le,lt,n,eq⟩

def PrefixOffer (T : RootedTree) (s : Nat) (A : Holes) (t : EntryState) (price : Nat) :=
  ∃ d y H p h P, ∃ c r : Nat, Ticket T s A t.need d y H p ∧ Axis T y s h ∧
    Good T y P ∧ (∀ e∈P, e.1≤h) ∧ c≤2 ∧ t.b= - (c : Int) ∧
    PrefixCost T y s h P H t.a t.l c r ∧
    price=p+d.length+h+2*P.length+r+(t.a+t.l+c)

def PrefixBudget (T : RootedTree) (w : World) (limit : Nat) :=
  ∃ t p f, PrefixOffer T w.robot w.holes t p ∧ SharedFront T w.robot w.holes t f ∧
    p+f+T.dep w.robot≤limit

theorem prefix_budget_iff {W : World} (vs : T.valid W.robot)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true) (n : Nat) :
    SolvesWithin T W n ↔ W.robot=T.root ∨ (W.robot≠T.root ∧ PrefixBudget T W n) := by
  rw [cut_budget_iff vs va ha]
  apply or_congr_right
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨t,_,f,⟨d,y,H,p,h,P,c,r,tkt,ax,rear,low,cap,neg,rg,rfl⟩,front,bill⟩
    obtain ⟨q,g,le⟩ := rg.prefixes ax rear (tkt.valid va)
    exact ⟨t,_,f,⟨d,y,H,p,h,P,c,q,tkt,ax,rear,low,cap,neg,g,rfl⟩,front,by omega⟩
  · rintro ⟨t,_,f,⟨d,y,H,p,h,P,c,r,tkt,ax,rear,low,cap,neg,rg,rfl⟩,front,bill⟩
    exact ⟨t,_,f,⟨d,y,H,p,h,P,c,r,tkt,ax,rear,low,cap,neg,rg.real,rfl⟩,front,bill⟩

-- CHECKPOINT prefix_budget_iff 把全局切口双向等价加强到两张已排序供应表。未固定棋盘到 groupChoice，未消去后方内部匹配。
#print axioms RearCost.prefixes
#print axioms PrefixCost.real
#print axioms prefix_budget_iff
end P2775Temporal
