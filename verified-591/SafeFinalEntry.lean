import SafeFinalSeed
import SafeFinalPay
import UnifiedCppHistory
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local

variable {T : RootedTree} {W : World}

def PrefixOK (v : List Nat) :=
  (cppPrefix v).length ≤ 4000 ∧
  ∀ i ∈ List.range (cppPrefix v).length, Index i (cppPrefix v).length ∧
    i+1 ≤ 4000 ∧ ∃ x, (cppPrefix v)[i]?=some x ∧ x ≤ 7994001

theorem prefix_ok {v : List Nat} (h : Small v 3999) : PrefixOK v := by
  have := h.1
  unfold PrefixOK
  rw [cppPrefix_len]
  refine ⟨by omega,?_⟩
  intro i m
  have := List.mem_range.mp m
  exact ⟨by unfold Index; omega,by omega,all_prefix h i (by omega)⟩
#print axioms prefix_ok

theorem direct_safe (j : Job T W) :
    let v := j.adj.sideDepths W.holes W.robot ++ [0]
    v.length ≤ 999 ∧ v.length+2 ≤ 1001 ∧ PrefixOK v ∧
    ∀ l ∈ List.range (cppPrefix v).length,
      (cppPrefix v)[l]?.getD 0+l ≤ 999000 ∧ Machine ((l:Int)+1) := by
  intro v
  have p := j.adj.base_perm j.vs j.ns j.ha
  have len : v.length ≤ 999 := by
    have h := p.length_eq
    rw [List.length_map] at h
    have b : (rearPoints T W.robot W.holes).length ≤ T.vertices.length := List.filter_sublist.length_le
    have := j.hi
    unfold v; omega
  have e := depth_vec j.hi p len
  have ord : DepthVec (ordered v) 999 := by
    have q : (ordered v).Perm v := nearest_perm _ _
    exact ⟨q.length_eq ▸ len,fun x m => e.2 x (q.mem_iff.mp m)⟩
  refine ⟨len,by omega,prefix_ok ⟨by omega,fun x m => Nat.le_trans (e.2 x m) (by decide)⟩,?_⟩
  intro l ml
  have le := List.mem_range.mp ml
  rw [cppPrefix_len] at le
  have cap : l ≤ (ordered v).length := by rw [ordered,(nearest_perm _ _).length_eq]; omega
  have := (slice_ok ord cap).2.1
  rw [cppPrefix,(running_spec _ _).2 l cap]
  simp only [Option.getD_some,Machine]; omega
#print axioms direct_safe

theorem ticket_bins (j : Job T W) {x : Ticket} (mem : x∈tickets j) :
    let t := x.2
    let v := forkDepths T W.holes t.y W.robot t.h t.m t.g
    DepthVec v.G 999 ∧ DepthVec v.S 999 ∧ DepthVec v.Y 999 := by
  intro t v
  obtain ⟨_,_,_,e,pos,_,ch⟩ := (ticket_fork j mem).entry j.vs j.ns
  have inv := e.indexed j.vs j.ns j.va j.ha pos ch
  have vh := (e.axis j.vs j.ns j.va j.ha).2.1
  have lim {l : List Nat} (h : l.length ≤ T.vertices.length) (u : Nat) :
      DepthVec (l.map (T.cutTree.distance u)) 999 :=
    depth_vec j.hi (List.Perm.refl _) (by rw [List.length_map]; have := j.hi; omega)
  exact ⟨lim (distinct_length inv.peer.unique (fun a m => vh a ((inv.peer.mem a).mp m).1)) _,
    lim (distinct_length inv.other.unique (fun a m => vh a ((inv.other.mem a).mp m).1)) _,
    lim (distinct_length inv.turn.unique (fun a m => vh a ((inv.turn.mem a).mp m).1)) _⟩
#print axioms ticket_bins

theorem ticket_pay (j : Job T W) {x : Ticket} (mem : x∈tickets j)
    {d : Nat} (hd : x.2.h=d+1) (r z : Pay) (ok : allowed T x.2.y (d+1) r z)
    (fit : (forkDepths T W.holes x.2.y W.robot (d+1) x.2.m x.2.g).fits (payCounts r z)) :
    PaySafe (forkDepths T W.holes x.2.y W.robot (d+1) x.2.m x.2.g) d x.2.base r z := by
  have a := ticket_bins j mem
  dsimp only at a
  rw [hd] at a
  have f := ticket_fork j mem
  rw [hd] at f
  have b := ticket_base j mem
  exact pay_safe a.1 a.2.1 a.2.2 fit (by omega) b.2.2.2
    (pay_nonnegative j.vs j.ns j.va j.ha f ok fit)
#print axioms ticket_pay
end P2775Temporal.Scan.Phys
