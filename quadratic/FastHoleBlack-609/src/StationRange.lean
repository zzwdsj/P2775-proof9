import TreeCost
namespace P2775Temporal
namespace Scan
variable {r : Layer} {rs : List Layer} {t : EntryState} {p : Pick}

def mValues (r : Layer) (rs : List Layer) (t : EntryState) (d s x y : Nat) :=
  let z : Pick := ⟨d,0,s,x,y⟩
  let av := ((rs.map holes).sum:Int)-(t.need.toNat-d:Nat)
  let T := ((rs.map targets).sum:Int)
  let K := ((t.a+t.l-x+y:Nat):Int)
  let b := t.b+own r t z-1-s+x
  let lo := max 0 (-av-b)
  let hi := min ((r.side.length:Int)-ds r z) (T-K-b)
  if 0≤av ∧ K≤T then List.range' lo.toNat (hi+1-lo).toNat else []

def picks (r : Layer) (rs : List Layer) (t : EntryState) :=
  (List.range (t.need.toNat+1)).flatMap fun d =>
  (List.range (r.canStop+1)).flatMap fun s =>
  (List.range (min t.a (1+s)+1)).flatMap fun x =>
  (List.range (1+s+1)).flatMap fun y =>
  (mValues r rs t d s x y).map fun m => Pick.mk d m s x y

theorem picks_spec : p∈picks r rs t ↔ stationLoops r rs t p := by
  cases p with
  | mk d m s x y =>
    simp only [picks,List.mem_flatMap,List.mem_range,List.mem_map,Pick.mk.injEq]
    constructor
    · rintro ⟨d',hd,s',hs,x',hx,y',hy,m',hm,rfl,rfl,rfl,rfl,rfl⟩
      simp only [mValues,stationLoops,own,ds,dc] at hm ⊢
      split at hm
      · rw [List.mem_range'_1] at hm; omega
      · simp at hm
    · intro g
      simp only [stationLoops,own,ds,dc] at g
      refine ⟨d,by omega,s,by omega,x,by omega,y,by omega,m,?_,rfl,rfl,rfl,rfl,rfl⟩
      simp only [mValues,own,ds,dc]
      rw [if_pos (by omega),List.mem_range'_1]
      omega
#print axioms picks_spec
end Scan
end P2775Temporal
