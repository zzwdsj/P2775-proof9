import PaymentLoop
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {T : RootedTree} {s u y : Nat} {A : Holes}

abbrev Ticket := Nat × ForkInput

def Vectors.mScan (b : Vectors) (blocked : Nat) (fixed need : Bool)
    (y h walk : Nat) : List Ticket :=
  (List.range' 1 b.sizeY).flatMap fun (m : Nat) =>
    let g := (b.y0:Int)+b.gf.length-blocked-m
    if 0≤g ∧ g≤(b.sizeG:Int) ∧ (fixed=true → m=b.y0) then
      let pre := walk+((m:Int)-b.y0).natAbs
      [(pre,⟨need,y,h,m,g.toNat,pre+(b.adjust m g.toNat).1⟩)]
    else []

theorem Vectors.pre_le (b : Vectors) (blocked : Nat) (fixed need : Bool)
    (y h walk : Nat) (x : Ticket) (m : x∈b.mScan blocked fixed need y h walk) :
    x.1≤x.2.base := by
  obtain ⟨_,_,a⟩ := List.mem_flatMap.mp m
  dsimp only at a
  split at a
  · obtain rfl := List.mem_singleton.mp a
    exact Nat.le_add_right _ _
  contradiction
#print axioms Vectors.pre_le

theorem Adj.m_scan (G : Adj T) (A : Holes) (vu : T.valid u) (nu : u≠T.root)
    (my : y∈G.kids u) (blocked : Nat) (fixed need : Bool) (h walk : Nat) :
    ((G.vectors A u y).mScan blocked fixed need y h walk).map Prod.snd=
      mLoop T A u y blocked fixed (fun m g => ⟨need,y,h,m,g,walk+forkPrice T A u y m g⟩) := by
  obtain ⟨a,b,c,e⟩ := G.vector_counts A vu nu my
  simp only [Vectors.mScan,mLoop,a,b,c,e,List.map_flatMap]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro m _
  dsimp only
  split
  · simp only [List.map_cons,List.map_nil,G.vector_adjust A vu nu my,forkPrice,net,
      List.cons.injEq,ForkInput.mk.injEq]
    simp only [true_and,and_true]
    omega
  rfl
#print axioms Adj.m_scan

def Adj.tickets (G : Adj T) (s : Nat) (A : Holes) : Seed → List Ticket
  | .child y => (G.vectors A s y).mScan 0 true false y 1 2
  | .probe y => (G.vectors A s y).mScan 0 false (!(A (T.par s))) y 1 4
  | .deep l u y => (G.vectors A u y).mScan (blockedCount T A (chainRegion l u))
      false false y (l.length+2) (2*(l.length+2)+chainPrice T A s l u)

theorem Adj.ticket_bound (G : Adj T) (z : Seed) (x : Ticket) (m : x∈G.tickets s A z) :
    x.1≤x.2.base := by
  cases z <;> exact Vectors.pre_le _ _ _ _ _ _ _ _ m
#print axioms Adj.ticket_bound

theorem Adj.ticket_map (G : Adj T) (vs : T.valid s) (ns : s≠T.root) (A : Holes)
    {z : Seed} (m : z∈G.seeds s) :
    (G.tickets s A z).map Prod.snd=expandSeed T s A z := by
  obtain ⟨vu,nu,my⟩ := seed_site G vs ns m
  cases z <;> simp only [Invocation.center,tip,invocation] at vu nu my <;>
    rw [Adj.tickets,G.m_scan A vu nu my,expandSeed] <;>
    apply congrArg (mLoop _ _ _ _ _ _) <;> funext i j <;>
    simp only [ForkInput.mk.injEq,true_and] <;> omega
#print axioms Adj.ticket_map
end Scan
end P2775Temporal
