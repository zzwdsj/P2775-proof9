import BudgetRounds
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

variable {T : RootedTree} {s h g : Nat} {A H : Holes} {C V : Region}

theorem joint_balanced (lay : P2775Temporal.Layout T V C i y)
    (pos : 1≤m) (cm : m≤T.vertices.countP (limb T i y))
    (cg : g≤T.vertices.countP (siblings T i y))
    (eq : m+g+blockedCount T A C=volume T A (limb T i y)+volume T A (siblings T i y)) :
    BalancedOn T A (joint T A V C i y m g) V := by
  have ch := lay.chosen A pos cm cg
  refine ⟨(lay.balance_iff ?_).mpr ?_,fun x hx => by simp [joint,hx]⟩
  · intro x hx; simp [joint,(lay.centers x hx).2,hx]
  · rw [ch.countY,ch.countG,eq]
#print axioms joint_balanced

theorem entry_volume {need : Bool} {path : List Nat}
    (e : CountEntry T s A need path y h H n) (vs : T.valid s) (ns : s≠T.root)
    (ha : A s=true) : (rearPoints T s A).length=(rearPoints T s H).length := by
  suffices volume T A (back T s (T.par s))=volume T H (back T s (T.par s)) by
    simpa [volume,List.countP_eq_length_filter,rearPoints,points] using this
  cases e with
  | direct => rfl
  | child vy _ cy pos =>
    exact (joint_balanced (shallow_layout vs ns vy cy) pos (volume_cap _ _ _) (volume_cap _ _ _)
      (by rw [shallow_blocked ha,Nat.add_zero])).balance
  | probe vy _ _ cy pos cm cg eq =>
    exact (joint_balanced (shallow_layout vs ns vy cy) pos cm cg
      (by rw [shallow_blocked ha,Nat.add_zero,eq])).balance
  | @deep l u y a path m g deep _ cy walk head pos cm cg eq =>
    have valid := P2775Tree.Walk.valid_vertices walk vs
    have lay := deep.layout valid head cy
    have bal := joint_balanced lay pos cm cg eq
    have down : Descent T s (a::path) y := by rw [← head]; simpa using deep.down (.last cy)
    have ca : Child T.par T.root s a := by cases down <;> assumption
    have va : T.valid a := valid a (by rw [head];simp)
    exact (bal.enlarge (fun _ hx => (below_back vs ns va ca hx).1)).balance
#print axioms entry_volume

theorem distinct_length {α : Type} {l w : List α} (nd : l.Nodup) (sub : l ⊆ w) :
    l.length≤w.length := by
  induction l generalizing w with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    obtain ⟨hx,nl⟩ := List.nodup_cons.mp nd
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (sub (.head _))
    have short : l ⊆ u++v := by
      intro a ma
      have := sub (.tail _ ma)
      have ne : a≠x := by rintro rfl; contradiction
      simpa [ne] using this
    have := ih nl short
    simp only [List.length_append,List.length_cons] at this ⊢
    omega
#print axioms distinct_length

end Scan
end P2775Temporal
