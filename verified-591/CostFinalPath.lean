import CostFinalWalk
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}

inductive Tick where
  | enter (u : Nat)
  | edge (v : Nat)
  | pop
  | leave

def starts (l : List Tick) := l.filterMap fun e => match e with
  | .enter u => some u
  | _ => none

-- The parent comparison is paid even when no child is called. The oracle
-- here is the already defined return value of that very child call.
def scanTicks (p : Nat) (answer : Nat → Search) (body : Nat → List Tick) :
    List Nat → List Tick
  | [] => []
  | v::vs =>
    .edge v :: (if v=p then scanTicks p answer body vs else
      body v ++ match answer v with
        | .miss => scanTicks p answer body vs
        | _ => [])

def pathTicks (g : Nat → List Nat) (t : Nat) : Nat → Nat → Nat → List Nat → List Tick
  | 0,_,_,_ => []
  | k+1,u,p,line =>
    let st := line++[u]
    let f := fun v => cppPath g t k v u st
    .enter u :: (if u=t then [.leave] else
      scanTicks p f (fun v => pathTicks g t k v u st) (g u) ++
        match visit f ((g u).filter (· != p)) with
        | .miss => [.pop,.leave]
        | _ => [.leave])

def Included (g : Nat → List Nat) (l : List Tick) (xs : List Nat) (extra := 0) :=
  (starts l).Sublist xs ∧ l.length≤walkBill g xs+extra

theorem scan_ticks (g : Nat → List Nat) (p : Nat) (f : Nat → Search)
    (body : Nat → List Tick) (F : Nat → List Nat)
    (ih : ∀ v, Included g (body v) (F v)) (vs : List Nat) :
    Included g (scanTicks p f body vs) ((vs.filter (· != p)).flatMap F) vs.length := by
  induction vs with
  | nil => simp [Included,scanTicks,starts,walkBill]
  | cons v vs recu =>
    obtain ⟨h,b⟩ := ih v
    obtain ⟨d,c⟩ := recu
    by_cases e : v=p
    · subst v
      simpa [Included,scanTicks,starts,walkBill,Nat.add_assoc] using
        And.intro d (Nat.succ_le_succ c)
    have a := h.append d
    have z := h.append (List.nil_sublist ((vs.filter (· != p)).flatMap F))
    simp only [Included,scanTicks,if_neg e,List.filter_cons,if_pos (bne_iff_ne.mpr e),
      if_true,List.flatMap_cons,List.length_cons]
    cases f v <;>
      simp only [starts,List.filterMap_cons,List.filterMap_append,List.length_append,
       List.length_cons,List.length_nil,walkBill,List.map_append,sum_append,List.append_nil] at * <;>
      constructor <;> first | assumption | omega
#print axioms scan_ticks

theorem path_included (g : Nat → List Nat) (t k u p : Nat) (line : List Nat) :
    Included g (pathTicks g t k u p line) (tour g k u p) := by
  induction k generalizing u p line with
  | zero => simp [Included,pathTicks,tour,starts,walkBill]
  | succ k ih =>
    let st := line++[u]
    let f := fun v => cppPath g t k v u st
    obtain ⟨a,b⟩ := scan_ticks g p f (fun v => pathTicks g t k v u st)
      (fun v => tour g k v u) (fun v => ih v u st) (g u)
    rw [pathTicks,tour]
    by_cases e : u=t
    · simp [Included,e,starts,walkBill]; omega
    simp only [if_neg e]
    change Included g (.enter u :: (scanTicks p f _ (g u) ++
      match visit f ((g u).filter (· != p)) with
      | .miss => [.pop,.leave]
      | _ => [.leave])) _
    have q := a.cons₂ u
    unfold st at b
    cases visit f ((g u).filter (· != p)) <;>
      simp only [Included,starts,List.filterMap_cons,List.filterMap_append,List.filterMap_nil,
        List.append_nil,List.length_cons,List.length_append,List.length_nil,walkBill,
        List.map_cons,List.sum_cons] at * <;> exact ⟨q,by omega⟩
#print axioms path_included

-- Any prefix, even inside a failed subtree. Frame returns and line pops
-- may occur at different times. Both populations are bounded by entries.
def active (pre : List Tick) :=
  (starts pre).length - (pre.filter fun e => match e with | .leave => true | _ => false).length
def lineSize (pre : List Tick) :=
  (starts pre).length - (pre.filter fun e => match e with | .pop => true | _ => false).length

theorem tick_prefix (j : Job T W) {l : List Tick} {xs : List Nat}
    (inc : Included j.adj.g l xs) (nd : xs.Nodup) (sub : xs ⊆ T.vertices)
    (pre rest : List Tick) (eq : l=pre++rest) :
    pre.length≤forestWork j ∧ (starts pre).Nodup ∧
    (starts pre).length≤T.vertices.length ∧ active pre≤T.vertices.length ∧
    lineSize pre≤T.vertices.length := by
  obtain ⟨a,b⟩ := inc
  obtain ⟨d,c⟩ := walk_subset j nd sub
  rw [eq,List.length_append] at b
  rw [eq,starts,List.filterMap_append] at a
  have h : (starts pre).Sublist xs := (List.sublist_append_left _ _).trans a
  have le := Nat.le_trans h.length_le d
  exact ⟨by omega,h.nodup nd,le,Nat.le_trans (Nat.sub_le _ _) le,
    Nat.le_trans (Nat.sub_le _ _) le⟩
#print axioms tick_prefix

theorem early_path (j : Job T W) (p : Nat) (pre rest : List Tick)
    (eq : pathTicks j.adj.g T.root (T.vertices.length+T.vertices.length) W.robot p []=pre++rest) :
    pre.length≤forestWork j ∧ (starts pre).Nodup ∧
    (starts pre).length≤T.vertices.length ∧ active pre≤T.vertices.length ∧
    lineSize pre≤T.vertices.length := by
  have h := tour_tree j.adj (T.vertices.length+T.vertices.length) W.robot p j.vs
  exact tick_prefix j (path_included _ _ _ _ _ _) h.1 h.2.1 pre rest eq
#print axioms early_path
end P2775Temporal.Scan.Phys
