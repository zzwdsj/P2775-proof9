import SuffixLower
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

abbrev Prices := EntryState → Nat → Prop
def Can (I : Prices) (rs : List Layer) (n : Nat) :=
  ∃ t c m, I t c ∧ Run t rs m ∧ c+m≤n

def infCost := 1000000000
def Under (B x : Nat) := B=infCost ∨ x≤B
def screened (rs : List Layer) (B : Nat) (I : Prices) : Prices :=
  fun t v => I t v ∧ Fits rs t ∧ Under B (v+lower rs t-cut t)

def nextPrice (I : Prices) (r : Layer) : Prices := fun u v =>
  ∃ t c p, I t c ∧ Legal r t p ∧ out r t p=u ∧ v=c+localFee r p+cut u

def batchPrice (I : Prices) (cs : List Layer) : Prices := fun u v =>
  ∃ t c d, I t c ∧ Batch t cs u d ∧ v=c+d

variable {I : Prices} {B : Nat}

theorem save_fee (c : Nat) (t : EntryState) (rs : List Layer) :
    c+cut t+lower rs t-cut t=c+lower rs t := by omega
#print axioms save_fee

theorem screened_iff (ord : Consecutive i rs) (later : 1<i) (lim : Under B n) :
    Can (screened rs B I) rs n ↔ Can I rs n := by
  constructor
  · rintro ⟨t,c,m,⟨h,_⟩,q,le⟩
    exact ⟨_,_,_,h,q,le⟩
  rintro ⟨t,c,m,h,q,le⟩
  refine ⟨_,_,_,⟨h,q.fits ord later,?_⟩,q,le⟩
  have := q.lower_bound
  unfold Under at *
  omega
#print axioms screened_iff

theorem next_iff : Can (nextPrice I r) rs n ↔ Can I (r::rs) n := by
  constructor
  · rintro ⟨_,_,_,⟨t,c,p,h,g,rfl,rfl⟩,tail,le⟩
    exact ⟨_,_,_,h,.cons g tail,by omega⟩
  rintro ⟨t,c,m,h,q,le⟩
  cases q with
  | cons g tail => exact ⟨_,_,_,⟨_,_,_,h,g,rfl,rfl⟩,tail,by omega⟩
#print axioms next_iff

theorem batch_iff (pos : 0<i) (order : Consecutive i (cs++rs))
    (plain : ∀ r∈cs, Plain r) (ne : cs≠[]) :
    Can (batchPrice I cs) rs n ↔ Can I (cs++rs) n := by
  constructor
  · rintro ⟨u,_,m,⟨t,c,d,h,bat,rfl⟩,tail,le⟩
    obtain ⟨q,run,low⟩ := (corridor_iff pos order plain ne (t:=t) (n:=d+m)).mpr
      ⟨u,d,m,bat,tail,Nat.le_refl _⟩
    exact ⟨_,_,_,h,run,by omega⟩
  rintro ⟨t,c,m,h,q,le⟩
  obtain ⟨u,d,k,g,rn,low⟩ := (corridor_iff pos order plain ne (t:=t) (n:=m)).mp
    ⟨m,q,Nat.le_refl _⟩
  exact ⟨u,c+d,k,⟨_,_,_,h,g,rfl⟩,rn,by omega⟩
#print axioms batch_iff

def rowOf (I : Prices) (k : Nat) (b : Int) (need : Bool) (H : List Label) :=
  ∀ y, y∈H ↔ y.1≤k ∧ I (labelState k b need y) y.2

variable {b : Int} {need : Bool} {H : List Label}

theorem key_filter (key : Key u t) (rs : List Layer) :
    (Fits rs u ↔ Fits rs t) ∧ lower rs u=lower rs t ∧ cut u=cut t := by
  obtain ⟨a,h,d⟩ := key
  simp only [Fits,lower,cut,left,right,a,h,d,iff_self,and_self]
#print axioms key_filter

def allowedKey (rs : List Layer) (B : Nat) (u : EntryState) :=
  Fits rs u ∧ Under B (lower rs u)
def keyCap (rs : List Layer) (B : Nat) (u : EntryState) :=
  if B=infCost then infCost else B-lower rs u+cut u

theorem station_generated
    (row : rowOf (screened rs B (nextPrice I r)) k b need H)
    (bound : ∀ x∈H, x.2≤infCost) :
    let u := labelState k b need (0,0)
    Generated (fun t c => I t c ∧ allowedKey rs B u) r (keyCap rs B u) k b need H := by
  intro u y
  rw [row y]
  constructor
  · rintro ⟨hy,⟨t,c,p,h,g,e,price⟩,fit,lim⟩
    have hi := bound y ((row y).mpr ⟨hy,⟨t,c,p,h,g,e,price⟩,fit,lim⟩)
    obtain ⟨same,lo,cutEq⟩ := key_filter (label_key (y:=(0,0)) hy (Nat.zero_le _) b need) rs
    refine ⟨hy,?_,t,c,p,⟨h,same.mpr fit,?_⟩,g,e,by rw [e,price]⟩
    · unfold keyCap
      change cut u=_ at cutEq
      change lower rs u=_ at lo
      rw [lo,cutEq]
      unfold Under at lim
      split <;> omega
    · change lower rs u=_ at lo
      rw [lo]
      unfold Under at *
      omega
  · rintro ⟨hy,cap,t,c,p,⟨h,fit,low⟩,g,e,price⟩
    obtain ⟨same,lo,cutEq⟩ := key_filter (label_key (y:=(0,0)) hy (Nat.zero_le _) b need) rs
    refine ⟨hy,⟨_,_,_,h,g,e,by rw [← e]; exact price⟩,same.mp fit,?_⟩
    change lower rs u=_ at lo
    change cut u=_ at cutEq
    unfold keyCap at cap
    rw [lo,cutEq] at cap
    rw [lo] at low
    unfold Under at *
    split at cap <;> omega
#print axioms station_generated

end Scan
end P2775Temporal
