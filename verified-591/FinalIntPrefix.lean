import FinalIntEntry
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local Pay
def Small (l : List Nat) (k : Nat) := l.length≤k ∧ ∀ x∈l, x≤1999
variable {l r : List Nat} {a b : Nat} {T : RootedTree} {W : World}

theorem Small.join (h : Small l a) (g : Small r b) : Small (l++r) (a+b) := by
  exact ⟨by rw [List.length_append]; exact Nat.add_le_add h.1 g.1,
    fun x m => (List.mem_append.mp m).elim (h.2 x) (g.2 x)⟩
#print axioms Small.join

theorem Small.pick (h : Small l a) (p : Prop) [Decidable p] (f : Bool) :
    Small (chooseRow f p l) a := by
  unfold chooseRow
  split
  · exact h
  · simp [Small]
#print axioms Small.pick

theorem pushed_small (d N : Nat) (lo : d≤N) (tiny : N≤999) (r z : Pay) (f : Bool) :
    Small (pushed d r z f) ((1+N)+(1+1)) := by
  have zero : Small [0] 1 := by simp [Small]
  have one : Small [1] 1 := by simp [Small]
  have succ : Small [d+1] 1 := by simp [Small]; omega
  have seq : Small (List.range' 1 d) N := by
    refine ⟨by simpa,?_⟩
    intro x m
    have := List.mem_range'_1.mp m
    omega
  have u : Small (if r=NONE then [] else chooseRow f (z≠NONE) [d+1]) 1 := by
    split
    · simp [Small]
    · exact succ.pick _ _
  have v : Small (if z=NONE then [] else chooseRow f False [1]) 1 := by
    split
    · simp [Small]
    · exact one.pick _ _
  exact ((zero.pick _ _).join (seq.pick _ _)).join (u.join v)
#print axioms pushed_small

theorem depths_small (T : RootedTree) (hi : T.vertices.length<1000) (cap : l.length≤T.vertices.length)
    (u d k : Nat) (hd : d≤999) :
    Small (((l.map (T.cutTree.distance u)).drop k).map (·+d)) T.vertices.length := by
  refine ⟨by simp; omega,?_⟩
  intro x m
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop my)
  have := dist_size T u z
  omega
#print axioms depths_small

theorem row_small (j : Job T W) {x : Ticket} (mem : x∈tickets j) (r z : Pay) (f : Bool) :
    let t := x.2
    let v := forkDepths T W.holes t.y W.robot t.h t.m t.g
    Small (cppRow v (t.h-1) r z f) (4*T.vertices.length+3) := by
  intro t v
  obtain ⟨_,_,_,e,pos,_,ch⟩ := (ticket_fork j mem).entry j.vs j.ns
  have inv := e.indexed j.vs j.ns j.va j.ha pos ch
  have vh := (e.axis j.vs j.ns j.va j.ha).2.1
  let d := t.h-1
  have hd : d≤999 := Nat.le_trans (Nat.sub_le _ _) (ticket_base j mem).2.1
  have dh : d≤T.vertices.length := by
    have b := (e.axis j.vs j.ns j.va j.ha).1
    have c := Nat.le_trans b.bound (depth_size b.vy)
    unfold d t; omega
  let k := payCounts r z
  have g : Small ((v.G.drop k.cg).map (·+d)) T.vertices.length :=
    depths_small T j.hi (distinct_length inv.peer.unique (fun a m => vh a ((inv.peer.mem a).mp m).1)) _ d _ hd
  have y : Small ((v.Y.drop k.cy).map (·+d)) T.vertices.length :=
    depths_small T j.hi (distinct_length inv.turn.unique (fun a m => vh a ((inv.turn.mem a).mp m).1)) _ d _ hd
  have s : Small (v.S.drop k.cs) T.vertices.length := by
    have h := depths_small T j.hi (distinct_length inv.other.unique
      (fun a m => vh a ((inv.other.mem a).mp m).1)) W.robot 0 k.cs (by decide)
    simpa [v,t,forkDepths,depths] using h
  have both : Small (if f then (v.G.drop k.cg).map (·+d) ++ v.S.drop k.cs else []) (T.vertices.length+T.vertices.length) := by
    split
    · exact g.join s
    · simp [Small]
  have h := both.join ((y.pick (r≠NONE ∨ z≠NONE) f).join (pushed_small d _ dh (by have := j.hi; omega) r z f))
  exact ⟨Nat.le_trans h.1 (by omega),h.2⟩
#print axioms row_small

theorem all_prefix (h : Small l 3999) (k : Nat) (cap : k≤l.length) :
    ∃ v, (cppPrefix l)[k]?=some v ∧ v≤7994001 := by
  have p : (ordered l).Perm l := nearest_perm _ _
  have lim := friend_prefix (ordered l) k (by rw [p.length_eq]; exact h.1)
    (fun x m => h.2 x (p.mem_iff.mp m))
  exact ⟨_,(running_spec (ordered l) 0).2 k (by rw [p.length_eq]; exact cap),by omega⟩
#print axioms all_prefix
end P2775Temporal.Scan.Phys
