import FinalIntegrationTicketScope
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Parent tests leave the stack unchanged. A failing path pop removes
-- a line element, and the following leave removes the frame.
def frames : List Tick → List Nat → Option (List Nat)
  | [],s => some s
  | .enter u::xs,s => frames xs (u::s)
  | .leave::xs,_::s => frames xs s
  | .leave::_,[] => none
  | .edge _::xs,s | .pop::xs,s => frames xs s

def Balanced (l : List Tick) := ∀ s, frames l s=some s

theorem frame_split (x y : List Tick) (s : List Nat) :
    frames (x++y) s=(frames x s).bind (frames y) := by
  induction x generalizing s with
  | nil => rfl
  | cons e x ih =>
    cases e <;> cases s <;> simp only [List.cons_append,frames,ih] <;> rfl
#print axioms frame_split

theorem frame_join {x y} (a : Balanced x) (b : Balanced y) : Balanced (x++y) := by
  intro s
  rw [frame_split,a]; exact b s
#print axioms frame_join

theorem frame_wrap {x} (a : Balanced x) (u : Nat) : Balanced (.enter u::(x++[.leave])) := by
  intro s
  rw [frames,frame_split,a]; rfl
#print axioms frame_wrap

theorem frame_cut {x y : List Tick} (a : Balanced (x++y)) :
    ∃ m, frames x []=some m ∧ m.length=active x ∧ frames y m=some [] := by
  have len (l : List Tick) (s m : List Nat) (e : frames l s=some m) :
      m.length+(l.filter fun t => match t with | .leave => true | _ => false).length=
        s.length+(starts l).length := by
    induction l generalizing s with
    | nil => simp [frames] at e; simp [e,starts]
    | cons t l ih =>
      cases t with
      | enter u => simpa [starts,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (u::s) e
      | leave =>
        cases s with
        | nil => contradiction
        | cons u s =>
          have := ih s e
          simp [starts] at this ⊢
          omega
      | pop | edge => exact ih s e
  have h := a []
  rw [frame_split] at h
  cases e : frames x [] with
  | none => simp [e] at h
  | some m =>
    rw [e] at h
    have k := len x [] m e
    rw [List.length_nil,Nat.zero_add] at k
    exact ⟨m,rfl,by unfold active; rw [← k]; exact (Nat.add_sub_cancel ..).symm,h⟩
#print axioms frame_cut

theorem dfs_frames (g : Nat → List Nat) (t k u p : Nat) (l : List Nat) :
    Balanced (ticks (dfs g t k u p l)) := by
  induction k generalizing u p l with
  | zero => exact fun _ => rfl
  | succ k ih =>
    let f := fun v => path g t k v u (l++[u])
    let body := fun v => dfs g t k v u (l++[u])
    have sc (vs : List Nat) : Balanced (ticks (scan p f body vs)) := by
      induction vs with
      | nil => exact fun _ => rfl
      | cons v vs h =>
        rw [scan]
        intro s
        by_cases e : v=p
        · rw [if_pos e]; exact h s
        rw [if_neg e]
        simp only [ticks,List.filterMap_cons,List.filterMap_append,frames]
        apply frame_join (ih v u (l++[u]))
        split
        · exact h
        · exact fun _ => rfl
    rw [dfs]
    split
    · exact fun _ => rfl
    simp only [ticks,List.filterMap_cons,List.filterMap_append]
    intro s
    have zz := sc (g u) (u::s)
    unfold ticks f body at zz
    rw [frames,frame_split,zz]
    split <;> rfl
#print axioms dfs_frames

theorem children_frames (allow : Nat → Bool) (checks : Nat → Log) (body : Nat → List Mark)
    (vs : List Nat) (a : ∀ v, Balanced ((body v).map tick)) :
    Balanced ((children allow checks body vs).map tick) := by
  induction vs with
  | nil => exact fun _ => rfl
  | cons v vs ih =>
    unfold children at *
    rw [List.flatMap_cons,List.map_append]
    apply frame_join _ ih
    intro s
    split
    · exact a v s
    · rfl
#print axioms children_frames

theorem group_frames (G : Adj T) (u : Nat) (allow : Nat → Bool) (checks : Nat → Log) (tail : Log) :
    Balanced ((group G u allow checks tail).map tick) := by
  have g (k v p d : Nat) : Balanced ((gather G.g k v p d).map tick) := by
    induction k generalizing v p d with
    | zero => exact fun _ => rfl
    | succ k ih =>
      rw [gather,List.map_cons,List.map_append]
      exact frame_wrap (children_frames _ _ _ _ fun w => ih w v (d+1)) v
  rw [group,List.map_cons,List.map_append]
  exact frame_wrap (children_frames _ _ _ _ fun w => g _ w u 1) u
#print axioms group_frames

def BucketTrace (A : Holes) (l : List Mark) := l.filterMap fun
  | .push u _ d => some (!A u,d)
  | _ => none

theorem bucket_rows (A : Holes) (l : List Mark) :
    selectRow true (BucketTrace A l)=l.filterMap (depth fun u => !A u) ∧
    selectRow false (BucketTrace A l)=l.filterMap (depth A) := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons e l ih =>
    cases e with
    | push u p d =>
      cases h : A u <;> simp [selectRow,BucketTrace,depth,h] at ih ⊢ <;> exact ih
    | _ => exact ih
#print axioms bucket_rows

def GroupLife (n : Nat) (A : Holes) (l : List Mark) :=
  let c := (l.filterMap (depth fun u => !A u)).length
  let f := (l.filterMap (depth A)).length
  c≤n ∧ f≤n ∧
  Scope (8*n) (routedHeap [] 0 0) (fillActs (BucketTrace A l) 0 0) (routedHeap [] c f) ∧
  Balanced (l.map tick) ∧
  ∀ x y, l=x++y → ∃ m, frames (x.map tick) []=some m ∧ frames (y.map tick) m=some [] ∧
    m.length≤n ∧ 2+4*c+4*f+2*(max c f+1)≤2+8*n+2*(n+1)

theorem root_life (j : Job T W) (name : String) (u : Nat) (skip : Option Nat)
    (vu : T.valid u) (nu : u≠T.root) :
    let l := rootTrace j.adj W.holes name u skip
    l.flatMap (markOp W.holes)=collectRoots j.adj W.holes name u skip ∧
    GroupLife T.vertices.length W.holes l := by
  intro l
  have a := root_eq j name u skip vu nu
  have b : Balanced (l.map tick) := group_frames _ _ _ _ _ 
  have c (H : Holes) : (l.filterMap (depth H)).length≤T.vertices.length := by
    have k := (fork_collect j u vu (mask T u skip) _ [] (List.append_nil _).symm).2.2.1
    unfold l rootTrace
    rw [colour_count]
    exact Nat.le_trans (List.length_filter_le ..) (by rw [List.length_tail]; omega)
  have d := c W.holes
  have e := c (fun u => !W.holes u)
  refine ⟨a.1,e,d,?_,b,?_⟩
  · have r := fill_scope (BucketTrace W.holes l) [] 0 0 (8*T.vertices.length)
    rw [(bucket_rows ..).1,(bucket_rows ..).2,Nat.zero_add,Nat.zero_add] at r
    exact (r (by change 0+_+_≤_; omega)).1
  · intro x y eq
    have h : l.map tick=x.map tick++y.map tick := by rw [eq,List.map_append]
    rw [h] at b
    obtain ⟨s,g,r,z⟩ := frame_cut b
    have w := (fork_collect j u vu _ _ _ (a.2.1.symm.trans h)).2.2.2.1
    exact ⟨_,g,z,by omega,by omega⟩
#print axioms root_life

end P2775Temporal.Scan.FinalIntegration
