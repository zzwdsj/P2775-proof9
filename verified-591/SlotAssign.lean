import SlotBuild
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

open Pay
variable {r z : Slot} {o t : Bins}

def Slot.localAt (r : Slot) (T : RootedTree) (y i : Nat) (k : Pay) :=
  r.kind=k → Inside T (ascent T y i) r.dst r.src

def portion (k r : Pay) (x : Nat) := if r=k then [x] else []

theorem allocate {xs : List Nat} {p q k : Pay} (fit : p.hit k + q.hit k ≤ xs.length) :
    ∃ x z, (p=k → x∈xs) ∧ (q=k → z∈xs) ∧
      portion k p x ++ portion k q z = xs.take (p.hit k + q.hit k) := by
  by_cases a : p=k <;> by_cases b : q=k <;>
    simp [portion,Pay.hit,a,b] at fit ⊢
  · cases xs with
    | nil => simp at fit
    | cons x xs =>
      cases xs with
      | nil => simp at fit
      | cons z xs => exact ⟨x,by simp,z,by simp⟩
  · cases xs with
    | nil => simp at fit
    | cons x xs => exact ⟨x,by simp⟩
  · cases xs with
    | nil => simp at fit
    | cons x xs => exact ⟨x,by simp⟩

def srcOf (p : Pay) (g s y : Nat) := if p=G then g else if p=S then s else y

theorem pick_stop {p k : Pay} (branch : p≠NONE → BranchAt T y i)
    (side : p=k → SideAt T y i x) :
    ∃ v, (p≠NONE → Parking T.cutTree (ascent T y) (T.dep y) i v) ∧
      (p=k → Inside T (ascent T y i) v x) := by
  by_cases e : p=k
  · obtain ⟨v,pk,m⟩ := side e
    exact ⟨v,fun _ => pk,fun _ => m⟩
  by_cases w : p=NONE
  · exact ⟨0,fun f => False.elim (f w),fun f => False.elim (e f)⟩
  obtain ⟨v,pk⟩ := branch w
  exact ⟨v,fun _ => pk,fun f => False.elim (e f)⟩

theorem LegalPay.assign {p q : Pay} (leg : LegalPay T y h p q) (inv : Inventory T y s h A o)
    (fit : o.fits (payCounts p q)) :
    ∃ r z : Slot, r.kind=p ∧ z.kind=q ∧ Slots T y h o r z ∧
      r.localAt T y 1 G ∧ z.localAt T y h S ∧ spent r z=o.first (payCounts p q) := by
  obtain ⟨xg,zg,ag,bg,eg⟩ := allocate (p:=p) (q:=q) (k:=G) fit.1
  obtain ⟨xs,zs,as',bs,es⟩ := allocate (p:=p) (q:=q) (k:=S) fit.2.1
  obtain ⟨xy,zy,ay,by',ey⟩ := allocate (p:=p) (q:=q) (k:=Y) fit.2.2
  obtain ⟨v,pv,iv⟩ := pick_stop (x:=srcOf p xg xs xy) leg.left (k:=G)
    (fun e => by simpa [srcOf,e] using ((inv.peer.mem _).mp (ag e)).2)
  obtain ⟨w,pw,iw⟩ := pick_stop (x:=srcOf q zg zs zy) (fun e => (leg.right e).2) (k:=S)
    (fun e => by simpa [srcOf,e] using ((inv.other.mem _).mp (bs e)).2.2)
  refine ⟨⟨p,srcOf p xg xs xy,v⟩,⟨q,srcOf q zg zs zy,w⟩,rfl,rfl,
    ⟨leg,pv,pw,?_,?_⟩,iv,iw,?_⟩
  · dsimp only [Slot.has]
    exact ⟨fun e => by simpa [srcOf,e] using ag e,fun e => by simpa [srcOf,e] using as' e,
      fun e => by simpa [srcOf,e] using ay e⟩
  · dsimp only [Slot.has]
    exact ⟨fun e => by simpa [srcOf,e] using bg e,fun e => by simpa [srcOf,e] using bs e,
      fun e => by simpa [srcOf,e] using by' e⟩
  · have one (p : Pay) (g s y v : Nat) :
        (Slot.mk p (srcOf p g s y) v).one G=portion G p g ∧
        (Slot.mk p (srcOf p g s y) v).one S=portion S p s ∧
        (Slot.mk p (srcOf p g s y) v).one Y=portion Y p y := by
      cases p <;> exact ⟨rfl,rfl,rfl⟩
    obtain ⟨a,b,c⟩ := one p xg xs xy v
    obtain ⟨d,e,f⟩ := one q zg zs zy w
    simp only [spent,a,b,c,d,e,f,eg,es,ey,Bins.first,payCounts]

#print axioms allocate
#print axioms pick_stop
#print axioms LegalPay.assign

end P2775Temporal
