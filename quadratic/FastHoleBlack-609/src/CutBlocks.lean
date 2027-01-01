import SplitTasks
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}

variable {R U K I F : List Wire}

def laid (R U K I F : List Wire) := (R++(U++K))++(I++F)
structure Blocks (T : RootedTree) (y s h : Nat) (P : List ParkEntry)
    (R U K I F : List Wire) : Prop where
  inner : ∀ e∈R, level T y e.1.2≤h ∧ level T y e.2≤h
  openOut : ∀ e∈U, level T y e.1.2≤h ∧ h<level T y e.2 ∧ Unlocked T y P e.1
  waitOut : ∀ e∈K, level T y e.1.2≤h ∧ h<level T y e.2 ∧ ¬Unlocked T y P e.1
  backIn : ∀ e∈I, h<level T y e.1.2 ∧ level T y e.2≤h
  later : ∀ e∈F, h<level T y e.1.2 ∧ h<level T y e.2

theorem divide_list {α : Type} (l : List α) (p : α → Prop) :
    ∃ a b, l.Perm (a++b) ∧ (∀ e∈a, p e) ∧ ∀ e∈b, ¬ p e := by
  classical
  exact ⟨l.filter (fun e => decide (p e)), l.filter (fun e => !decide (p e)),
    (List.filter_append_perm _ _).symm,by simp,by simp⟩

theorem blocks_exist (T : RootedTree) (y s h : Nat) (P : List ParkEntry) (L : List Wire) :
    ∃ R U K I F, L.Perm (laid R U K I F) ∧ Blocks T y s h P R U K I F := by
  obtain ⟨X,Y,a,b,c⟩ := divide_list L (fun e => level T y e.1.2≤h)
  obtain ⟨R,Z,f,r,g⟩ := divide_list X (fun e => level T y e.2≤h)
  obtain ⟨I,F,l,i,j⟩ := divide_list Y (fun e => level T y e.2≤h)
  obtain ⟨U,K,m,u,k⟩ := divide_list Z (fun e => Unlocked T y P e.1)
  have out : ∀ e∈U++K, level T y e.1.2≤h ∧ h<level T y e.2 := by
    intro e he
    have hz := m.mem_iff.mpr he
    exact ⟨b _ (f.mem_iff.mpr (List.mem_append_right _ hz)),Nat.lt_of_not_le (g _ hz)⟩
  refine ⟨R,U,K,I,F,a.trans ((f.trans (m.append_left _)).append l),?_,?_,?_,?_,?_⟩
  · exact fun e he => ⟨b _ (f.mem_iff.mpr (List.mem_append_left _ he)),r e he⟩
  · intro e he
    have t := out _ (List.mem_append_left _ he)
    exact ⟨t.1,t.2,u _ he⟩
  · intro e he
    have t := out _ (List.mem_append_right _ he)
    exact ⟨t.1,t.2,k _ he⟩
  · exact fun e he => ⟨Nat.lt_of_not_le (c _ (l.mem_iff.mpr (List.mem_append_left _ he))),i _ he⟩
  · exact fun e he => ⟨Nat.lt_of_not_le (c _ (l.mem_iff.mpr (List.mem_append_right _ he))),
      Nat.lt_of_not_le (j _ he)⟩

def Covers (p : Nat → Prop) (l : List Nat) := l.Nodup ∧ ∀ x, x∈l ↔ p x

theorem split_covers {l r : List Nat} {p q : Nat → Prop}
    (dis : ∀ x, p x → q x → False) (left : ∀ x∈l, ¬q x) (right : ∀ x∈r, ¬p x) :
    Covers (fun x => p x ∨ q x) (l++r) ↔ Covers p l ∧ Covers q r := by
  simp only [Covers,nodup_append_iff,List.mem_append]
  constructor
  · rintro ⟨⟨nl,nr,_⟩,m⟩
    exact ⟨⟨nl,fun x => ⟨fun h => ((m x).mp (.inl h)).resolve_right (left _ h),
      fun h => ((m x).mpr (.inl h)).resolve_right fun t => right _ t h⟩⟩,
      ⟨nr,fun x => ⟨fun h => ((m x).mp (.inr h)).resolve_left (right _ h),
      fun h => ((m x).mpr (.inr h)).resolve_left fun t => left _ t h⟩⟩⟩
  · rintro ⟨⟨nl,a⟩,⟨nr,b⟩⟩
    exact ⟨⟨nl,nr,fun x hx y hy e => dis x ((a _).mp hx) (e.symm ▸ (b _).mp hy)⟩,
      fun x => or_congr (a x) (b x)⟩

theorem dst_blocks (R U K I F : List Wire) :
    ((laid R U K I F).map Prod.snd).Perm
      ((R.map Prod.snd ++ I.map Prod.snd) ++ ((U.map Prod.snd ++ K.map Prod.snd) ++ F.map Prod.snd)) := by
  have eq : (laid R U K I F).Perm ((R++I)++((U++K)++F)) := by
    unfold laid
    rw [List.append_assoc R,List.append_assoc R,← List.append_assoc (U++K),← List.append_assoc I]
    exact (List.Perm.append_right F List.perm_append_comm).append_left R
  simpa only [List.map_append] using eq.map Prod.snd

-- CHECKPOINT blocks_exist 同时拆出内弧、立即外送、锁定外送、借入和前方内弧，不限制两个方向并存。
#print axioms blocks_exist
#print axioms dst_blocks
end P2775Temporal
