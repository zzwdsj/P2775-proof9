import CostFinalFork
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}

def atTicket (j : Job T W) (x : Ticket) :=
  j.adj.vectors W.holes (ascent T x.2.y 1) x.2.y

theorem scan_tip (b : Vectors) (n : Nat) (fixed need : Bool) (y h walk : Nat)
    (x : Ticket) (m : x∈b.mScan n fixed need y h walk) : x.2.y=y := by
  obtain ⟨_,_,a⟩ := List.mem_flatMap.mp m
  dsimp only at a
  split at a
  · obtain rfl := List.mem_singleton.mp a
    rfl
  contradiction
#print axioms scan_tip

theorem native_adjust (j : Job T W) (x : Ticket) (m : x∈tickets j) :
    let b := atTicket j x
    b.sizeY≤T.vertices.length ∧ b.sizeG≤T.vertices.length ∧ AdjustedOK b x := by
  obtain ⟨z,mz,a⟩ := List.mem_flatMap.mp m
  have seed := (List.mem_filter.mp ((first_only (j.adj.seenKey W.holes) []
    ((j.adj.seeds W.robot).filter (probeGuard T W.robot W.holes))).1 mz)).1
  have y : x.2.y=tip z := by cases z <;> exact scan_tip _ _ _ _ _ _ _ _ a
  obtain ⟨vu,nu,my⟩ := seed_site j.adj j.vs j.ns seed
  have u := ((j.adj.kid vu nu).mp my).2.2
  have eq : atTicket j x=seedVectors j z := by
    unfold atTicket seedVectors
    rw [y,show ascent T (tip z) 1=T.par (tip z) from rfl,u]
  rw [eq]
  obtain ⟨sy,sg,_⟩ := vector_cap j seed
  have hi := Nat.le_of_lt_succ j.hi
  have lim := (ticket_base j m).2.2.2
  refine ⟨sy,sg,?_⟩
  cases z <;> exact scan_adjust _ _ _ _ _ _ _ a (Nat.le_trans sy hi) (Nat.le_trans sg hi) lim
#print axioms native_adjust

-- Shrink: copy the suffix. Grow: copy free, append occupied and sort.
-- extra=1 extends the same vector through yy.insert, including relocation.
def adjustFee (free m extra : Nat) :=
  (free-m)+(m-free)+1+life (min free m) (m-free+extra)+
    (if free<m then sortCharge m else 0)

theorem adjust_fee {n a m e : Nat} (u : a≤n) (v : m≤n) (w : e≤1) :
    adjustFee a m e≤7*n+9+sortCharge n := by
  have := (vector_life (min a m) (m-a+e)).1
  have := sort_mono v
  unfold adjustFee
  split <;> omega
#print axioms adjust_fee

def ticketFee (j : Job T W) (B : Nat) (x : Ticket) :=
  let b := atTicket j x
  let i := x.2.m-1
  if x.1>B then 1 else
    10+adjustFee b.yf.length i 1+2*i+adjustFee b.gf.length x.2.g 0

theorem tickets_fee (j : Job T W) (B : Nat) :
    let n := T.vertices.length
    ((tickets j).map (ticketFee j B)).sum≤
      (tickets j).length*(16*n+28+2*sortCharge n) := by
  intro n
  apply map_cap
  intro x m
  obtain ⟨sy,sg,h⟩ := native_adjust j x m
  dsimp only [Vectors.sizeY,Vectors.sizeG,AdjustedOK] at sy sg h
  unfold n
  have := adjust_fee (n:=T.vertices.length) (a:=(atTicket j x).yf.length)
    (m:=x.2.m-1) (e:=1) (by omega) (by omega) (by decide)
  have := adjust_fee (n:=T.vertices.length) (a:=(atTicket j x).gf.length)
    (m:=x.2.g) (e:=0) (by omega) (by omega) (by decide)
  dsimp only [ticketFee]
  split <;> omega
#print axioms tickets_fee
end P2775Temporal.Scan.Phys
