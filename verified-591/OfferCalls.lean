import PayCalls
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

variable {A : Holes} {base : List Nat} {fs : List ForkInput}
def ForkList (T : RootedTree) (s : Nat) (A : Holes) (fs : List ForkInput) :=
  ∀ f, f∈fs ↔ ArithmeticFork T s A f.need f.y f.h f.m f.g f.base

def rawCalls (T : RootedTree) (s : Nat) (A : Holes) (base : List Nat) (fs : List ForkInput) :=
  directCalls base ++ fs.flatMap (payCalls T s A)

theorem raw_spec (perm : base.Perm ((rearPoints T s A).map (T.cutTree.distance s)))
    (fork : ForkList T s A fs) :
    pricesOf (rawCalls T s A base fs)=ArithmeticOffer T s A := by
  funext t c
  apply propext
  change (t,c)∈directCalls base ++ fs.flatMap (payCalls T s A) ↔ _
  rw [List.mem_append,List.mem_flatMap]
  change pricesOf (directCalls base) t c ∨ (∃ f∈fs, pricesOf (payCalls T s A f) t c) ↔ _
  rw [direct_calls perm,ArithmeticOffer]
  apply or_congr (Iff.rfl)
  constructor
  · rintro ⟨f,m,h⟩
    obtain ⟨r,z,ok,b,d,a,e⟩ := (pay_calls _ _ _ _ _ _).mp h
    exact ⟨_,_,_,_,_,r,z,d.symm ▸ (fork _).mp m,ok,b,a,e⟩
  · rintro ⟨y,h,m,g,v,r,z,f,ok,b,a,e⟩
    exact ⟨⟨t.need,y,h,m,g,v⟩,(fork _).mpr f,(pay_calls _ _ _ _ _ _).mpr ⟨r,z,ok,b,rfl,a,e⟩⟩
#print axioms raw_spec

def checkOffer (M B : Nat) (rs : List Layer) (direct : Bool) (v : EntryState × Nat) :=
  let (t,c) := v
  decide (t.a+t.l<M ∧ max (left t) t.need.toNat≤(rs.map holes).sum ∧ c≤B) &&
    (direct || testLimit B (c+lower rs t-cut t))

def offerCalls (T : RootedTree) (s : Nat) (A : Holes) (B : Nat)
    (base : List Nat) (fs : List ForkInput) :=
  let check := checkOffer (initWidth T s A) B (rows T s A)
  (directCalls base).filter (check true) ++
    (fs.flatMap (payCalls T s A)).filter (check false)

theorem offer_spec (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A)
    (ha : A s=true) (hi : T.vertices.length<1000) (B : Nat)
    (perm : base.Perm ((rearPoints T s A).map (T.cutTree.distance s))) (fork : ForkList T s A fs) :
    pricesOf (offerCalls T s A B base fs)=entriesFor T s A B (DirectPrice T s A) := by
  funext t c
  apply propext
  have eq : ArithmeticOffer T s A t c ↔
      (t,c)∈directCalls base ∨ (t,c)∈fs.flatMap (payCalls T s A) := by
    rw [← raw_spec perm fork,pricesOf,rawCalls,List.mem_append]
  have small (m : ArithmeticOffer T s A t c) (w : t.a+t.l<initWidth T s A) : c<infCost := by
    have := (capacity_totals vs va).1
    unfold initWidth at w
    have := offer_size m vs ns va ha (by omega)
    have := (int_margin _ hi).1
    rw [Nat.mul_assoc 100] at this
    omega
  have direct : DirectPrice T s A t c ↔ (t,c)∈directCalls base := by
    rw [← direct_calls perm]; rfl
  simp only [pricesOf,offerCalls,List.mem_append,List.mem_filter,checkOffer,
    Bool.and_eq_true,decide_eq_true_eq,Bool.true_or,Bool.false_or,and_true,testLimit]
  constructor
  · rintro (⟨m,w,a,h⟩|⟨m,⟨w,a,h⟩,l⟩)
    · exact ⟨eq.mpr (.inl m),w,a,.inr h,.inl (direct.mpr m)⟩
    exact ⟨eq.mpr (.inr m),w,a,.inr h,.inr l⟩
  · rintro ⟨m,w,a,h,l⟩
    have le : c≤B := by have := small m w; unfold Under at h; omega
    by_cases d : (t,c)∈directCalls base
    · exact .inl ⟨d,w,a,le⟩
    exact .inr ⟨(eq.mp m).resolve_left d,⟨w,a,le⟩,l.resolve_left (mt direct.mp d)⟩
#print axioms offer_spec
end Scan
end P2775Temporal
