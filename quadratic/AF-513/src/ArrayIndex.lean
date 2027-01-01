import TreeCapacity
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

def addr (width stride tag key off : Nat) := (tag*width+key)*stride+off

theorem radix_lt (i j w x : Nat) (ix : i<j) (hx : x<w) : i*w+x<j*w := by
  have := Nat.mul_le_mul_right w ix
  rw [Nat.succ_mul] at this
  omega
#print axioms radix_lt

theorem radix_eq {i j w x y : Nat} (hx : x<w) (hy : y<w)
    (eq : i*w+x=j*w+y) : i=j ∧ x=y := by
  have e : i=j := by
    rcases Nat.lt_trichotomy i j with lt|e|gt
    · have := radix_lt _ _ _ _ lt hx; omega
    · exact e
    · have := radix_lt _ _ _ _ gt hy; omega
  exact ⟨e,by rw [e] at eq; omega⟩
#print axioms radix_eq

theorem addr_bound {w s : Nat} (hi : i<n) (hk : k<w) (hx : a<s) :
    addr w s i k a<n*w*s :=
  radix_lt _ _ _ _ (radix_lt _ _ _ _ hi hk) hx
#print axioms addr_bound

theorem addr_inj {w s : Nat} (ha : a<w) (hb : b<w) (hy : y<s) (hz : z<s)
    (eq : addr w s i a y=addr w s j b z) : i=j ∧ a=b ∧ y=z := by
  obtain ⟨e,rfl⟩ := radix_eq hy hz eq
  exact ⟨(radix_eq ha hb e).1,(radix_eq ha hb e).2,rfl⟩
#print axioms addr_inj

def whereId (K H : Nat) (t : EntryState) :=
  addr (K+1) (K+H+1) t.need.toNat (t.a+t.l) (t.b+H).toNat

theorem where_safe (ok : Fits rs t) (tk : (rs.map targets).sum≤k)
    (hh : (rs.map holes).sum≤n) :
    -(n:Int)≤t.b ∧ t.b≤(k:Int) ∧ t.a+t.l≤k ∧
    whereId k n t<2*(k+1)*(k+n+1) := by
  unfold Fits right left at ok
  exact ⟨by omega,by omega,by omega,
    addr_bound (by cases t.need <;> decide) (by omega) (by omega)⟩
#print axioms where_safe

theorem where_key (k n : Nat)
    (ht : -(n:Int)≤t.b ∧ t.b≤(k:Int) ∧ t.a+t.l≤k)
    (hu : -(n:Int)≤u.b ∧ u.b≤(k:Int) ∧ u.a+u.l≤k)
    (e : whereId k n t=whereId k n u) : Key t u := by
  unfold whereId at e
  obtain ⟨a,h,b⟩ := addr_inj (by omega) (by omega) (by omega) (by omega) e
  exact ⟨h,by omega,by cases ht : t.need <;> cases hu : u.need <;> simp_all⟩
#print axioms where_key

def cacheId (n r : Nat) (t : EntryState) (d : Nat) :=
  addr (r+1) (2*n+1) (t.need.toNat+d) (min t.a r) (t.b+n).toNat

theorem cache_safe (ha : -(n:Int)≤t.b) (hb : t.b≤(n:Int)) (give : d≤t.need.toNat) :
    cacheId n k t d<3*(k+1)*(2*n+1) := by
  have : t.need.toNat≤1 := by cases t.need <;> decide
  exact addr_bound (by omega) (by omega) (by omega)
#print axioms cache_safe

theorem cache_hit {f g : Bool}
    (ht : -(n:Int)≤t.b ∧ t.b≤(n:Int)) (hu : -(n:Int)≤u.b ∧ u.b≤(n:Int))
    (e : cacheId n cs.length t f.toNat=cacheId n cs.length u g.toNat)
    (mt : Mode f t cs) (mu : Mode g u cs) : bWalk f t cs=bWalk g u cs := by
  unfold cacheId at e
  obtain ⟨a,h,b⟩ := addr_inj (by omega) (by omega) (by omega) (by omega) e
  have eq : f=g ∧ t.need=u.need := by
    cases f <;> cases g <;> cases tx : t.need <;> cases ux : u.need <;>
      simp [Mode,tx,ux] at a mt mu ⊢
  rw [eq.1]
  exact bWalk_cache _ _ _ h (by omega) eq.2
#print axioms cache_hit

theorem init_safe (hc : k≤2) (need : Bool) (ha : a<m) (hl : b<m) :
    addr m m (2*k+need.toNat) a b<6*m*m :=
  addr_bound (by cases need <;> simp <;> omega) ha hl
#print axioms init_safe

end Scan
end P2775Temporal
