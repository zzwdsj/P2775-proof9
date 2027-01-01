import SeenScan
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

def probeGuard (T : RootedTree) (s : Nat) (A : Holes) : Seed → Bool
  | .probe _ => A (T.par s) || decide (0<((rows T s A).map holes).sum)
  | _ => true

theorem probe_guard {z : Seed} {B : Nat} {t : EntryState} {c : Nat}
    (m : (t,c)∈seedOutput T s A z)
    (ok : checkOffer (initWidth T s A) B (rows T s A) false (t,c)=true) :
    probeGuard T s A z=true := by
  cases z with
  | child | deep => rfl
  | probe y =>
    obtain ⟨f,mf,call⟩ := List.mem_flatMap.mp m
    rw [expandSeed,m_loop] at mf
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := mf
    obtain ⟨_,_,_,_,e,_⟩ := (pay_calls _ _ _ _ _ _).mp call
    change t.need=(!A (T.par s)) at e
    simp only [checkOffer,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases h : A (T.par s)
    · simp [probeGuard,h] 
      have lim := ok.1.2.1
      simp [e,h] at lim
      omega
    simp [probeGuard,h]
#print axioms probe_guard

def Adj.kept (G : Adj T) (A : Holes) (s : Nat) :=
  firstOnly (G.seenKey A) [] ((G.seeds s).filter (probeGuard T s A))

theorem Adj.kept_spec (G : Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (B : Nat) (t : EntryState) (c : Nat)
    (ok : checkOffer (initWidth T s A) B (rows T s A) false (t,c)=true) :
    (t,c)∈(G.kept A s).flatMap (seedOutput T s A) ↔
    (t,c)∈(G.seeds s).flatMap (seedOutput T s A) := by
  obtain ⟨sub,rep⟩ := first_only (G.seenKey A) [] ((G.seeds s).filter (probeGuard T s A))
  rw [List.mem_flatMap,List.mem_flatMap]
  constructor
  · rintro ⟨z,m,h⟩
    exact ⟨z,(List.mem_filter.mp (sub m)).1,h⟩
  · rintro ⟨z,m,h⟩
    obtain ⟨q,mq,e⟩ := (rep z (List.mem_filter.mpr ⟨m,probe_guard h ok⟩)).resolve_left (by simp)
    exact ⟨q,mq,G.seen_transfer vs ns va ha m (List.mem_filter.mp (sub mq)).1 e h⟩
#print axioms Adj.kept_spec
end Scan
end P2775Temporal
