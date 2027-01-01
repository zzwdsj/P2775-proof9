import StationLoops
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

theorem sweep_skip (no : don true t cs=0) : sweep true t cs=sweep false t cs := by
  induction cs generalizing t with
  | nil => rfl
  | cons r cs ih =>
    have e := (don_cons true r t cs).1
    have zero : takeReal true r t=0 := by omega
    have q := ih (t:=flowNext true r t) (by omega)
    simp only [flowNext,zero] at q
    rw [sweep,sweep,zero,show takeReal false r t=0 by simp [takeReal],q]
#print axioms sweep_skip

def Mode (f : Bool) (t : EntryState) (cs : List Layer) :=
  f=true → t.need=true ∧ cs.any Layer.realHole=true

theorem sweep_mode (f : Bool) (t : EntryState) (cs : List Layer) :
    ∃ g, Mode g t cs ∧ sweep f t cs=sweep g t cs := by
  by_cases ok : Mode f t cs
  · exact ⟨f,ok,rfl⟩
  cases f with
  | false => exact ⟨false,by simp [Mode],rfl⟩
  | true =>
    refine ⟨false,by simp [Mode],sweep_skip ?_⟩
    simp [Mode] at ok
    cases e : t.need <;> simp [don,e] at ok ⊢
    exact ok
#print axioms sweep_mode

def yRoom (u : EntryState) (r : Nat) (rs : List Layer) (y : Nat) :=
  max 0 (-u.b)+u.need.toNat≤((rs.map holes).sum:Int) ∧
    (y:Int)≤min (r:Int) (((rs.map targets).sum:Int)-u.a-u.l-max 0 u.b)

theorem y_room : yRoom u n rs y ↔ y≤n ∧ Fits rs (lockMore u y) := by
  simp only [yRoom,Fits,lockMore,right,left]
  omega
#print axioms y_room

def priceTest (B c : Nat) (f : Bool) (t : EntryState) (cs rs : List Layer) (y : Nat) :=
  Under B (c+preSave f t cs y+lower rs (lockMore (sweep f t cs).1 y))

theorem price_break (B c : Nat) (f : Bool) (t : EntryState) (cs rs : List Layer)
    (le : z≤y) (ok : priceTest B c f t cs rs y) : priceTest B c f t cs rs z := by
  have lt := Nat.mul_le_mul le (Nat.sub_le_sub_right le 1)
  let v := (sweep f t cs).1
  have lb' := lb_mono targets rs (show right (lockMore v z)≤right (lockMore v y) by
    simp only [right,lockMore]; omega)
  unfold priceTest Under preSave lower at *
  change lb targets rs (right (lockMore (sweep f t cs).1 z)) ≤
    lb targets rs (right (lockMore (sweep f t cs).1 y)) at lb'
  simp only [left,lockMore,right] at ok lb' ⊢
  omega
#print axioms price_break

variable {I : Prices} {B : Nat}

def corridorStream (I : Prices) (B : Nat) (cs rs : List Layer) : Prices :=
  fun u v => ∃ t c f y, I t c ∧ Mode f t cs ∧ yRoom (sweep f t cs).1 cs.length rs y ∧
    (∀ z≤y, priceTest B c f t cs rs z) ∧ u=lockMore (sweep f t cs).1 y ∧
    v=c+preSave f t cs y+cut u

theorem corridor_stream : corridorStream I B cs rs=screened rs B (batchPrice I cs) := by
  funext u v
  apply propext
  constructor
  · rintro ⟨t,c,f,y,h,_,room,ok,rfl,rfl⟩
    obtain ⟨hy,fit⟩ := y_room.mp room
    refine ⟨⟨_,_,_,h,⟨f,y,hy,rfl,rfl⟩,by omega⟩,fit,?_⟩
    rw [save_fee]
    exact ok y (Nat.le_refl _)
  · rintro ⟨⟨t,c,_,h,⟨f,y,hy,rfl,rfl⟩,rfl⟩,fit,ok⟩
    obtain ⟨g,mode,e⟩ := sweep_mode f t cs
    have ep : preSave f t cs y=preSave g t cs y := by rw [preSave,preSave,e]
    rw [e] at fit
    rw [e,ep,← Nat.add_assoc,save_fee] at ok
    rw [e,ep]
    exact ⟨t,c,g,y,h,mode,y_room.mpr ⟨hy,fit⟩,fun _ le => price_break _ _ _ _ _ _ le ok,rfl,
      by omega⟩
#print axioms corridor_stream

end Scan
end P2775Temporal
