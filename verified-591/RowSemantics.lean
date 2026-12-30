import RowHistory
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}
variable {es : List Receipt} {e : Receipt} {P : List Pulse} {q : Pulse} {Y : List Nat}

variable {k cap : Nat} {x y z : Label} {L H : List Label}

variable {b : Int} {I : EntryState → Nat → Prop}

def labelState (k : Nat) (b : Int) (need : Bool) (x : Label) : EntryState :=
  ⟨x.1,k-x.1,b,need⟩

def Accepts (k : Nat) (b : Int) (need : Bool) (L : List Label) (rs : List Layer) (n : Nat) :=
  ∃ x∈L, ∃ d, Run (labelState k b need x) rs d ∧ x.2+d≤n

theorem label_key (hx : x.1≤k) (hy : y.1≤k) (b : Int) (need : Bool) :
    Key (labelState k b need y) (labelState k b need x) :=
  ⟨by simp only [labelState]; omega,rfl,rfl⟩
#print axioms label_key

theorem Represents.cases (rep : Represents k y x) (hy : y.1≤k) :
    Dominates y x ∨ (Central k x ∧ Central k y ∧ y.2+4≤x.2) := by
  unfold Represents Dominates Central at *
  omega
#print axioms Represents.cases

theorem copy_label (run : Run (labelState k b need x) rs d)
    (hx : x.1≤k) (hy : y.1≤k) (dom : Dominates y x) (le : x.2+d≤n) :
    Run (labelState k b need y) rs d ∧ y.2+d≤n := by
  have key := label_key hx hy b need
  exact ⟨run.copy ⟨key.1,key.2.1,key.2.2,dom.1⟩,Nat.le_trans (Nat.add_le_add_right dom.2 _) le⟩
#print axioms copy_label

theorem compress_before (st : Station r) (valid : ∀ x∈H, x.1≤k ∧ x.2≤cap) :
    Accepts k b need (compress cap k H) (r::rs) n ↔ Accepts k b need H (r::rs) n := by
  obtain ⟨_,sub,keep⟩ := compress_spec valid
  constructor
  · rintro ⟨x,m,h⟩
    exact ⟨_,sub m,h⟩
  rintro ⟨x,m,d,run,le⟩
  obtain ⟨y,my,rep⟩ := keep _ m
  have hx := (valid _ m).1
  have hy := (valid _ (sub my)).1
  rcases rep.cases hy with dom|⟨cx,cy,low⟩
  · exact ⟨_,my,d,copy_label run hx hy dom le⟩
  obtain ⟨f,g,pay⟩ := run.before st (label_key hx hy b need) cx cy
  exact ⟨_,my,_,g,by omega⟩
#print axioms compress_before

-- A row of station outputs at a fixed key, with a possible price cap.
-- I records the incoming states and prices; it need not itself be compressed.
def Generated (I : EntryState → Nat → Prop) (r : Layer) (cap k : Nat) (b : Int)
    (need : Bool) (H : List Label) :=
  ∀ y, y∈H ↔ y.1≤k ∧ y.2≤cap ∧ ∃ t c p, I t c ∧ Legal r t p ∧
    out r t p=labelState k b need y ∧ y.2=c+localFee r p+cut (out r t p)

theorem Generated.boundary (gen : Generated I r cap k b need H) (st : Station r)
    (mx : x∈H) (my : y∈H) (cx : Central k x) (cy : Central k y) (le : y.2+4≤x.2) :
    ∃ z∈H, ¬Central k z ∧ Dominates z x := by
  obtain ⟨hx,cost,_⟩ := (gen _).mp mx
  obtain ⟨hy,_,u,c,p,inside,leg,eq,pay⟩ := (gen _).mp my
  have mid : Mid (out r u p) := by rw [eq]; exact cy
  have key : Key (out r u p) (labelState k b need x) := by
    rw [eq]; exact label_key hx hy _ _
  obtain ⟨g,small,better,fee⟩ := leg.after st mid key cx
  let v := out r u (upgrade p)
  have shape : v.a+v.l=k := by
    have e : v.a+v.l=x.1+(k-x.1) := better.1
    omega
  have low : v.l≤2 := small
  have high : x.1≤v.a := better.2.2.2
  let z : Label := (v.a,c+localFee r (upgrade p)+cut v)
  have same : cut v=cut (out r u p) := by
    rw [better.cut_eq]
    unfold cut
    rw [key.1,key.2.1]
  have cheap : z.2≤x.2 := by
    change c+localFee r (upgrade p)+cut v≤_
    rw [same]
    omega
  have state : v=labelState k b need z := by
    have hb : v.b=b := better.2.1
    have hn : v.need=need := better.2.2.1
    change v=⟨v.a,k-v.a,b,need⟩
    rw [show k-v.a=v.l by omega,← hb,← hn]
  exact ⟨z,(gen _).mpr ⟨show v.a≤k by omega,Nat.le_trans cheap cost,u,c,_,inside,g,state,rfl⟩,
    fun h => False.elim ((show ¬3≤k-v.a by omega) h.2),high,cheap⟩
#print axioms Generated.boundary

theorem compress_after (st : Station r) (gen : Generated I r cap k b need H) :
    Accepts k b need (compress cap k H) rs n ↔ Accepts k b need H rs n := by
  have valid (x) (m : x∈H) : x.1≤k ∧ x.2≤cap := ⟨((gen _).mp m).1,((gen _).mp m).2.1⟩
  obtain ⟨_,sub,keep⟩ := compress_spec valid
  constructor
  · rintro ⟨x,m,h⟩
    exact ⟨_,sub m,h⟩
  rintro ⟨x,m,d,run,le⟩
  obtain ⟨y,my,rep⟩ := keep _ m
  have hx := (valid _ m).1
  have hy := (valid _ (sub my)).1
  rcases rep.cases hy with dom|⟨cx,cy,low⟩
  · exact ⟨_,my,d,copy_label run hx hy dom le⟩
  obtain ⟨z,mz,edge,dom⟩ := gen.boundary st m (sub my) cx cy low
  obtain ⟨w,mw,rep⟩ := keep _ mz
  have wd := rep.resolve_right fun h => edge h.1
  have dx : Dominates w x := ⟨Nat.le_trans dom.1 wd.1,Nat.le_trans wd.2 dom.2⟩
  exact ⟨_,mw,d,copy_label run hx (valid _ (sub mw)).1 dx le⟩
#print axioms compress_after

end Scan
end P2775Temporal
