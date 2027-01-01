import ArithmeticFork
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

open Pay
variable {p q : Pay} {t : EntryState}

def branchCount (T : RootedTree) (y i : Nat) :=
  T.vertices.countP (fun x => decide (level T y x=i ∧ x≠ascent T y i))

theorem branch_count (ax : Axis T y s h) (lo : 0<i) (hi : i≤h) :
    BranchAt T y i ↔ 0<branchCount T y i := by
  rw [branchCount,List.countP_pos_iff]
  constructor
  · rintro ⟨v,p⟩
    have side : SideAt T y i v := ⟨v,p,branch_self p.edge.2.2⟩
    exact ⟨v,p.edge.2.1,decide_eq_true ⟨side.level_eq ax.vy,side.off⟩⟩
  · rintro ⟨x,_,e⟩
    obtain ⟨l,ne⟩ := of_decide_eq_true e
    obtain ⟨v,p,_⟩ := side_at_level ax.vy lo (Nat.lt_of_le_of_lt hi ax.strict) l ne
    exact ⟨v,p⟩

def allowed (T : RootedTree) (y h : Nat) (p q : Pay) :=
  (p≠NONE → 0<branchCount T y 1) ∧ (q≠NONE → 1<h ∧ 0<branchCount T y h) ∧
  (p=Y → 1<h) ∧ (q=Y → p≠NONE)

theorem allowed_iff (ax : Axis T y s h) (pos : 0<h) :
    allowed T y h p q ↔ LegalPay T y h p q := by
  rw [allowed,← branch_count ax (by decide : 0<1) pos,← branch_count ax pos (Nat.le_refl _)]
  exact ⟨fun a => ⟨a.1,a.2.1,a.2.2.1,a.2.2.2⟩,fun a => ⟨a.left,a.right,a.relay,a.direct⟩⟩

theorem pay_cap (p q : Pay) : payFront p q≤2 := by
  unfold payFront Pay.hit
  split <;> split <;> decide

def entryPrice (v : Bins) (h base : Nat) (p q : Pay) (a l : Nat) :=
  base + 2*(payLayers h p q).length + numericFee v h p q a l + (a+l+payFront p q)

def ArithmeticOffer (T : RootedTree) (s : Nat) (A : Holes) (t : EntryState) (n : Nat) :=
  (t.need=false ∧ t.a=0 ∧ t.b=0 ∧ t.l≤(rearPoints T s A).length ∧ n=lockedPrice T s A t.l) ∨
  ∃ y h m g base r z, ArithmeticFork T s A t.need y h m g base ∧
    allowed T y h r z ∧ t.b= - (payFront r z : Int) ∧
    admissible (forkDepths T A y s h m g) h r z t.a t.l ∧
    n=entryPrice (forkDepths T A y s h m g) h base r z t.a t.l

theorem ArithmeticOffer.real (offer : ArithmeticOffer T s A t n) (vs : T.valid s)
    (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    StationOffer T s A t n := by
  rcases offer with ⟨need,a,b,cap,price⟩|⟨y,h,m,g,base,p,q,f,ok,neg,adm,price⟩
  · have e : CountEntry T s A t.need [] s 0 A 0 := by rw [need]; exact .direct
    have r := direct_price vs ns va cap
    refine ⟨[],s,0,A,0,[],0,_,e,by simp [Good,ValidParks],by simp,by decide,by simpa using b,
      (direct_station vs ns va).mpr ⟨a,rfl,cap,r.2⟩,?_⟩
    simp [price,a,← r.2]
  · obtain ⟨d,H,k,e,pos,eq,ch⟩ := f.entry vs ns
    obtain ⟨ax,vh,span⟩ := e.axis vs ns va ha
    have sp := span.resolve_left (Nat.ne_of_gt pos)
    have inv := e.indexed vs ns va ha pos ch
    have cost : ParkingCost T y s h (forkBins T A y s h m g) p q t.a t.l
        (numericFee (forkDepths T A y s h m g) h p q t.a t.l) :=
      numeric_iff.mpr ⟨(allowed_iff ax pos).mp ok,adm,rfl⟩
    obtain ⟨P,pk,low,ly,rc⟩ := cost.real inv sp ns vh
    refine ⟨d,y,h,H,k,P,_,_,e,pk,low,pay_cap p q,neg,rc,?_⟩
    rw [price,entryPrice,eq,← ly,layers,List.length_map]

#print axioms branch_count
#print axioms allowed_iff
#print axioms pay_cap
#print axioms ArithmeticOffer.real

end P2775Temporal
