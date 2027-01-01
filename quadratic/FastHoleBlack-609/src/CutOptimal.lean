import EdgePartition
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x : Nat} {A B : Holes} {p : PairList Nat}

-- Uncrossing two opposite shipments cannot increase the charge of any compatible cut.
theorem uncross_sep {R Q : Region} {b c e : Nat} (ok : Compatible R Q)
    (ha : R a=true) (hb : R b=false) (hc : R c=false) (he : R e=true) :
    sep Q a e + sep Q c b ≤ sep Q a b + sep Q c e := by
  cases qa : Q a <;> cases qb : Q b <;> cases qc : Q c <;> cases qe : Q e <;>
    simp [sep,qa,qb,qc,qe]
  · exact ok ⟨b,c,a,e,hb,qb,hc,qc,ha,qa,he,qe⟩
  · exact ok ⟨c,b,e,a,hc,qc,hb,qb,he,qe,ha,qa⟩

theorem uncross_dist {R : Region} {b c e : Nat} {L : List Region}
    (ok : ∀ Q∈L, Compatible R Q) (mem : R∈L)
    (ha : R a=true) (hb : R b=false) (hc : R c=false) (he : R e=true) :
    dist L a e + dist L c b < dist L a b + dist L c e := by
  induction L with
  | nil => contradiction
  | cons Q L ih =>
    have le := uncross_sep (ok Q (.head _)) ha hb hc he
    have tail : ∀ q∈L, Compatible R q := fun q h => ok q (.tail _ h)
    rcases List.mem_cons.mp mem with eq|h
    · subst Q
      have rest : dist L a e + dist L c b ≤ dist L a b + dist L c e := by
        rw [dist_symm L c e]
        apply le_pairC
        intro q hq
        have g := uncross_sep (tail q hq) ha hb hc he
        unfold pairA pairC
        rw [show sep q e c = sep q c e by simp [sep,eq_comm]]
        exact g
      simp only [dist]
      have : sep R a e + sep R c b < sep R a b + sep R c e := by simp [sep,ha,hb,hc,he]
      omega
    · have := ih tail h
      simp only [dist]
      omega

theorem Delta.repair {q : PairList Nat} (h : Delta A B p)
    (hs : (src p).Perm (src q)) (hd : (dst p).Perm (dst q)) : Delta A B q :=
  ⟨⟨hs.nodup_iff.mp h.well.sources,hd.nodup_iff.mp h.well.targets,
    fun z hz g => h.well.disjoint z (hs.mem_iff.mpr hz) (hd.mem_iff.mpr g)⟩,
    fun z => hs.mem_iff.symm.trans (h.sources z),fun z => hd.mem_iff.symm.trans (h.targets z)⟩

def Directed (R : Region) (p : PairList Nat) :=
  ∀ i∈p, R i.1=true → R i.2=false → ∀ j∈p, R j.1=false → R j.2=true → False

theorem Delta.directed (h : Delta A B p)
    (opt : ∀ q, Delta A B q → cost T.cutTree.distance p ≤ cost T.cutTree.distance q)
    {R : Region} (mem : R∈T.safeCuts) : Directed R p := by
  rintro ⟨a,b⟩ hi ha hb ⟨c,e⟩ hj hc he
  have perm := List.perm_cons_erase hi
  have ne : (c,e)≠(a,b) := by
    intro eq
    cases eq
    exact Bool.noConfusion (ha.symm.trans hc)
  have perm2 := List.perm_cons_erase ((List.mem_cons.mp (perm.mem_iff.mp hj)).resolve_left ne)
  obtain ⟨q,both⟩ : ∃ q : PairList Nat, p.Perm ((a,b)::(c,e)::q) :=
    ⟨_,perm.trans (List.Perm.cons _ perm2)⟩
  have better : Delta A B ((a,e)::(c,b)::q) :=
    (h.permute both).repair (List.Perm.refl _) (List.Perm.swap _ _ _)
  have le := opt _ better
  rw [cost_perm _ both] at le
  have lt := uncross_dist (fun Q hQ => rooted_compatible T R mem Q hQ) mem ha hb hc he
  change dist T.safeCuts a e + dist T.safeCuts c b < dist T.safeCuts a b + dist T.safeCuts c e at lt
  simp only [cost,CutTree.distance,RootedTree.cutTree] at le
  omega

#print axioms Delta.directed

theorem Directed.exact_cost {R : Region} (h : Directed R p) :
    cost (sep R) p = net ((src p).countP R) ((dst p).countP R) := by
  by_cases out : ∃ e∈p, R e.1=true ∧ R e.2=false
  · obtain ⟨e,he,g,k⟩ := out
    have one : ∀ i∈p, R i.1=false → R i.2=true → False := h e he g k
    suffices eq : (src p).countP R = (dst p).countP R + cost (sep R) p by
      unfold net
      omega
    clear h he
    induction p with
    | nil => simp [src,dst,cost]
    | cons i p ih =>
      have tail := ih (fun j hj => one j (.tail _ hj))
      have no := one i (.head _)
      cases i with
      | mk a b =>
        simp only [src,dst,List.countP_map] at tail
        cases x : R a <;> cases y : R b <;>
          simp [x,y,List.countP_cons,src,dst,cost,sep] at no ⊢ <;> omega
  · have one : ∀ i∈p, R i.1=true → R i.2=false → False :=
      fun i hi g k => out ⟨i,hi,g,k⟩
    suffices eq : (dst p).countP R = (src p).countP R + cost (sep R) p by
      unfold net
      omega
    clear h out
    induction p with
    | nil => simp [src,dst,cost]
    | cons i p ih =>
      have tail := ih (fun j hj => one j (.tail _ hj))
      have no := one i (.head _)
      cases i with
      | mk a b =>
        simp only [src,dst,List.countP_map] at tail
        cases x : R a <;> cases y : R b <;>
          simp [x,y,List.countP_cons,src,dst,cost,sep] at no ⊢ <;> omega

theorem Delta.exact_bill (h : Delta A B p) (va : ValidHoles T.cutTree A)
    (vb : ValidHoles T.cutTree B) (dir : ∀ R∈T.safeCuts, Directed R p) :
    cost T.cutTree.distance p = totalBill T A B := by
  suffices aux : ∀ L : List Region, L ⊆ T.safeCuts →
      cost (dist L) p = (L.map (cutBill T A B)).sum by
    simpa only [totalBill,edgeBill,CutTree.distance,RootedTree.cutTree,RootedTree.safeCuts,
      List.map_map,Function.comp_def] using aux T.safeCuts (List.Subset.refl _)
  intro L
  induction L with
  | nil =>
    intro _
    simp only [List.map_nil,List.sum_nil]
    clear dir h
    induction p with
    | nil => rfl
    | cons e p ih => cases e; simp [cost,dist] at ih ⊢; exact ih
  | cons R l ih =>
    intro sub
    have b := h.flow va vb R
    rw [cost_cut_cons,ih (fun _ hm => sub (.tail _ hm)),
      (dir R (sub (.head _))).exact_cost,List.map_cons,List.sum_cons]
    unfold cutBill net
    omega

theorem Delta.minimize (h : Delta A B p) (va : ValidHoles T.cutTree A)
    (vb : ValidHoles T.cutTree B) :
    ∃ q, Delta A B q ∧ cost T.cutTree.distance q = totalBill T A B := by
  obtain ⟨n,⟨q,hq,eq⟩,opt⟩ := minimum_nat
    (fun n => ∃ q, Delta A B q ∧ cost T.cutTree.distance q=n) ⟨_,p,h,rfl⟩
  subst n
  exact ⟨q,hq,hq.exact_bill va vb fun _ mem =>
    hq.directed (fun r hr => opt _ ⟨r,hr,rfl⟩) mem⟩

#print axioms Delta.exact_bill
#print axioms Delta.minimize

end P2775Temporal
