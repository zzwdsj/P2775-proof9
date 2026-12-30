import SaveFilter
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

variable {I J : Prices} {B cap : Nat} {b : Int} {need : Bool} {H : List Label}

theorem compress_last (last : r.terminal=true) (valid : ∀ x∈H, x.1≤k ∧ x.2≤cap) :
    Accepts k b need (compress cap k H) [r] n ↔ Accepts k b need H [r] n := by
  obtain ⟨_,sub,keep⟩ := compress_spec valid
  constructor
  · rintro ⟨x,m,h⟩
    exact ⟨_,sub m,h⟩
  rintro ⟨x,m,d,run,le⟩
  obtain ⟨y,my,rep⟩ := keep _ m
  have hx := (valid _ m).1
  have hy := (valid _ (sub my)).1
  have small : x.1≤1 := ((finish_iff last).mp run).2.1
  have dom : Dominates y x := rep.resolve_right (fun h => by have := h.1.1; omega)
  exact ⟨_,my,_,copy_label run hx hy dom le⟩
#print axioms compress_last

theorem compress_sentinel (st : Station r) (gen : Generated I r cap k b need H)
    (bound : ∀ x∈H, x.2≤infCost) :
    Accepts k b need (compress infCost k H) rs n ↔ Accepts k b need H rs n := by
  have valid (x) (m : x∈H) : x.1≤k ∧ x.2≤infCost := ⟨((gen _).mp m).1,bound _ m⟩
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
#print axioms compress_sentinel

abbrev Table := Nat → Int → Bool → List Label
def Enumerates (I : Prices) (L : Table) := ∀ k b h, rowOf I k b h (L k b h)
def Bounded (L : Table) := ∀ k b h x, x∈L k b h → x.2≤infCost
def packed (L : Table) : Prices := fun t c =>
  (t.a,c)∈compress infCost (t.a+t.l) (L (t.a+t.l) t.b t.need)
def Boundary (rs : List Layer) :=
  (∃ r tail, rs=r::tail ∧ Station r) ∨ (∃ r, rs=[r] ∧ r.terminal=true)

variable {L : Table}

theorem pack_iff (en : Enumerates I L) (bound : Bounded L)
    (safe : ∀ k b h, Accepts k b h (compress infCost k (L k b h)) rs n ↔
                        Accepts k b h (L k b h) rs n) :
    Can (packed L) rs n ↔ Can I rs n := by
  constructor
  · rintro ⟨⟨a,l,b,h⟩,c,m,mem,q,le⟩
    have valid (x) (mx : x∈L (a+l) b h) :=
      And.intro ((en _ _ _ x).mp mx).1 (bound _ _ _ _ mx)
    have sub := (compress_spec valid).2.1
    have price := ((en _ _ _ _).mp (sub mem)).2
    exact ⟨_,_,_,by simpa [labelState,show a+l-a=l by omega] using price,q,le⟩
  rintro ⟨⟨a,l,b,h⟩,c,m,p,q,le⟩
  have mem : (a,c)∈L (a+l) b h := (en _ _ _ _).mpr ⟨by simp,by simpa [labelState,show a+l-a=l by omega] using p⟩
  obtain ⟨x,mx,d,tail,low⟩ := (safe _ _ _).mpr ⟨_,mem,m,by simpa [labelState,show a+l-a=l by omega] using q,le⟩
  have valid (z) (mz : z∈L (a+l) b h) :=
    And.intro ((en _ _ _ z).mp mz).1 (bound _ _ _ _ mz)
  have hx := (valid _ ((compress_spec valid).2.1 mx)).1
  refine ⟨_,_,_,?_,tail,low⟩
  simp only [packed,labelState,show x.1+(a+l-x.1)=a+l by omega]
  exact mx
#print axioms pack_iff

theorem packed_station (st : Station r) (ord : Consecutive i rs) (later : 1<i)
    (lim : Under B n) (en : Enumerates (screened rs B (nextPrice I r)) L)
    (bound : Bounded L) : Can (packed L) rs n ↔ Can I (r::rs) n := by
  refine (pack_iff en bound ?_).trans ((screened_iff ord later lim).trans next_iff)
  intro k b h
  exact compress_sentinel st (station_generated (en k b h) (bound k b h)) (bound k b h)
#print axioms packed_station

theorem packed_corridor (pos : 0<i) (order : Consecutive i (cs++rs))
    (plain : ∀ r∈cs, Plain r) (ne : cs≠[]) (edge : Boundary rs)
    (ord : Consecutive j rs) (later : 1<j) (lim : Under B n)
    (en : Enumerates (screened rs B (batchPrice I cs)) L) (bound : Bounded L) :
    Can (packed L) rs n ↔ Can I (cs++rs) n := by
  refine (pack_iff en bound ?_).trans ((screened_iff ord later lim).trans
    (batch_iff pos order plain ne))
  intro k b h
  have valid (x) (mx : x∈L k b h) := And.intro ((en _ _ _ x).mp mx).1 (bound _ _ _ _ mx)
  rcases edge with ⟨r,tail,rfl,st⟩|⟨r,rfl,last⟩
  · exact compress_before st valid
  · exact compress_last last valid
#print axioms packed_corridor

end Scan
end P2775Temporal
