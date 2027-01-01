import AFEntryMin
import MainCppXor
namespace P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Scan Pay

def afSeeds (G : Scan.Adj T) (s : Nat) :=
  (if 2≤(G.kids s).length then (G.kids s).map Seed.child ++
    (if T.par s≠T.root then (G.kids s).map Seed.probe else []) else []) ++ G.cppDeep s

theorem afSeeds_eq (G : Scan.Adj T) {s : Nat} (vs : T.valid s) (ns : s≠T.root) :
    afSeeds G s=G.seeds s := by
  have deg := (G.degree vs ns).length_eq
  rw [List.length_cons] at deg
  simp [afSeeds,Adj.seeds,G.cpp_deep vs ns,show (2≤(G.kids s).length)↔3≤(G.g s).length by omega]

def keepChanged (T : RootedTree) (s : Nat) (A : Holes) (z : Seed) (f : ForkInput) : Bool :=
  match z with
  | .probe y => f.m != volume T A (limb T s y)
  | _ => true

def afTickets (G : Scan.Adj T) (s : Nat) (A : Holes) (z : Seed) : List ForkInput :=
  ((G.tickets s A z).map Prod.snd).filter (keepChanged T s A z)

def afInputs (G : Scan.Adj T) (s : Nat) (A : Holes) : List ForkInput :=
  (afSeeds G s).flatMap (afTickets G s A)

theorem afInput_sound (G : Scan.Adj T) {s : Nat} {A : Holes} {f : ForkInput}
    (vs : T.valid s) (ns : s≠T.root) (mem : f∈afInputs G s A) :
    ArithmeticFork T s A f.need f.y f.h f.m f.g f.base := by
  obtain ⟨z,mz,mf⟩ := List.mem_flatMap.mp mem
  rw [afSeeds_eq G vs ns] at mz
  have m := (List.mem_filter.mp mf).1
  rw [G.ticket_map vs ns A mz] at m
  exact (seed_calls A (G.cover vs ns) f).mp (List.mem_flatMap.mpr ⟨z,mz,m⟩)

theorem ordinary_input_or_unchanged_probe (G : Scan.Adj T) {s y h m g base : Nat} {A : Holes} {need : Bool}
    (vs : T.valid s) (ns : s≠T.root)
    (f : ArithmeticFork T s A need y h m g base) :
    ForkInput.mk need y h m g base∈afInputs G s A ∨
    (h=1 ∧ m=volume T A (limb T s y) ∧ g=volume T A (siblings T s y)
       ∧ ForkAt T s y ∧ T.valid y ∧ Child T.par T.root s y ∧ 1≤m ∧
       base=forkPrice T A s y m g+4) := by
  let t := ForkInput.mk need y h m g base
  have a := (seed_calls A (G.cover vs ns) t).mpr f
  obtain ⟨z,mz,mf⟩ := List.mem_flatMap.mp a
  by_cases keep : keepChanged T s A z t=true
  · left
    apply List.mem_flatMap.mpr
    refine ⟨z,by rwa [afSeeds_eq G vs ns],?_⟩
    unfold afTickets
    rw [G.ticket_map vs ns A mz]
    exact List.mem_filter.mpr ⟨mf,keep⟩
  · right
    cases z with
    | child x => simp [keepChanged] at keep
    | deep l u x => simp [keepChanged] at keep
    | probe x =>
      have om := (G.cover vs ns _).mp mz
      cases om with
      | @probe x vy np fork cy =>
        rw [expandSeed,m_loop] at mf
        obtain ⟨m',g',lo,hi,hg,eq,nothing,e⟩ := mf
        have he : t.m=volume T A (limb T s x) := by simpa [keepChanged] using keep
        have ey : t.y=x := congrArg ForkInput.y e
        have eh : t.h=1 := congrArg ForkInput.h e
        have em : t.m=m' := congrArg ForkInput.m e
        have eg : t.g=g' := congrArg ForkInput.g e
        have eb : t.base=forkPrice T A s x m' g'+4 := congrArg ForkInput.base e
        dsimp [t] at *
        subst x m' g'
        refine ⟨eh,he,by omega,fork y,vy,cy,lo,eb⟩

#print axioms afSeeds_eq
#print axioms afInput_sound
#print axioms ordinary_input_or_unchanged_probe
theorem child_mem (G : Scan.Adj T) {s y : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (vy : T.valid y) (f : ForkAt T s y)
    (cy : Child T.par T.root s y) (lo : 1≤volume T A (limb T s y)) :
    let m := volume T A (limb T s y)
    let g := volume T A (siblings T s y)
    ForkInput.mk false y 1 m g (adjustPrice T A s y m g+2)∈afInputs G s A := by
  let m := volume T A (limb T s y)
  let g := volume T A (siblings T s y)
  have z : Seed.child y∈G.seeds s := (G.cover vs ns _).mpr (.child vy f cy)
  apply List.mem_flatMap.mpr
  refine ⟨.child y,by rwa [afSeeds_eq G vs ns],?_⟩
  unfold afTickets
  rw [G.ticket_map vs ns A z,List.mem_filter]
  refine ⟨?_,rfl⟩
  rw [expandSeed,m_loop]
  refine ⟨m,g,lo,volume_cap _ _ _,volume_cap _ _ _,rfl,fun _=>rfl,?_⟩
  simp [m,g,forkPrice,P2775Temporal.net]

def InitOffer (G : Scan.Adj T) (s : Nat) (A : Holes) (t : EntryState) (p : Nat) : Prop :=
  (t.need=false ∧ t.a=0 ∧ t.b=0 ∧ t.l≤(rearPoints T s A).length ∧
    p=DirectCodePrice T s A t.l) ∨
  ∃ f∈afInputs G s A, ∃ r z,
    t.need=f.need ∧ t.b= -(payFront r z:Int) ∧ allowed T f.y f.h r z ∧
    let v := forkDepths T A f.y s f.h f.m f.g
    v.fits (payCounts r z) ∧ t.a≤(codeImmediate v f.h r z).length ∧
    t.l≤lockLen f.h r z+(codeLockedTail v f.h r z).length ∧
    (p:Int)=codeBase v f.h f.base r z t.a+codeLockFee v f.h r z t.l

def InitBudget (G : Scan.Adj T) (W : World) (B : Nat) :=
  ∃ (t : EntryState) (p f : Nat),
    InitOffer G W.robot W.holes t p ∧
    (∃ n≤(f:Int), GreedyRun (initial t) (Scan.rows T W.robot W.holes) n) ∧
    p+f+T.dep W.robot≤B

theorem init_offer_sound (G : Scan.Adj T) {s : Nat} {A : Holes} {t : EntryState} {p : Nat}
    (vs : T.valid s) (ns : s≠T.root) (h : InitOffer G s A t p) : CodeOffer T s A t p := by
  rcases h with d|⟨f,m,r,z,hn,hb,ok,fit,ca,cl,eq⟩
  · exact Or.inl d
  · have ar := afInput_sound G vs ns m
    rw [← hn] at ar
    exact Or.inr ⟨f.y,f.h,f.m,f.g,f.base,r,z,ar,ok,hb,fit,ca,cl,eq⟩

theorem init_budget_iff (G : Scan.Adj T) {W : World}
    (vs : T.valid W.robot) (ns : W.robot≠T.root) (va : ValidHoles T.cutTree W.holes)
    (ha : W.holes W.robot=true) (B : Nat) :
    InitBudget G W B ↔ CodeBudget T W B := by
  constructor
  · rintro ⟨t,p,f,off,g,le⟩
    exact ⟨t,p,f,init_offer_sound G vs ns off,g,le⟩
  · rintro ⟨t,p,f,off,⟨n,nle,run⟩,le⟩
    rcases off with d|⟨y,h,m,g,base,r,z,ar,ok,hb,fit,ca,cl,eq⟩
    · exact ⟨t,p,f,Or.inl d,⟨n,nle,run⟩,le⟩
    · rcases ordinary_input_or_unchanged_probe G vs ns ar with mem|⟨eh,em,eg,fork,vy,cy,lo,eb⟩
      · exact ⟨t,p,f,Or.inr ⟨_,mem,r,z,rfl,hb,ok,fit,ca,cl,eq⟩,⟨n,nle,run⟩,le⟩
      · subst h m g base
        let tt := EntryState.mk t.a t.l (-(payFront r z:Int)) false
        have hz : z≠NONE→1<1 := fun q=>(ok.2.1 q).1
        let v := forkDepths T W.holes y W.robot 1 (volume T W.holes (limb T W.robot y))
          (volume T W.holes (siblings T W.robot y))
        have adm := (code_admissible v 1 r z t.a t.l (by decide) hz).mpr ⟨fit,ca,cl⟩
        obtain ⟨off',cmp⟩ := unchanged_probe_offer vy fork cy lo ok adm
        let base' := adjustPrice T W.holes W.robot y (volume T W.holes (limb T W.robot y))
          (volume T W.holes (siblings T W.robot y))+2
        let p' := entryPrice v 1 base' r z t.a t.l
        have feeOld := code_fork_fee ar vs ns va ha ok adm
        have pp : p'≤p := by
          dsimp [p',base',v] at *
          omega
        have cod' := (code_offer_iff vs ns va ha).mpr off'
        have f' : ArithmeticFork T W.robot W.holes false y 1
           (volume T W.holes (limb T W.robot y)) (volume T W.holes (siblings T W.robot y)) base' :=
          .child vy fork cy lo
        have codeprice := code_fork_fee f' vs ns va ha ok adm
        have inp := child_mem G vs ns vy fork cy lo
        have offinit : InitOffer G W.robot W.holes tt p' :=
          Or.inr ⟨_,inp,r,z,rfl,rfl,ok,fit,ca,cl,codeprice⟩
        have eqt : t=⟨t.a,t.l,-(payFront r z:Int),t.need⟩ := by cases t; simp_all
        have g' : GreedyRun (initial ⟨t.a,t.l,-(payFront r z:Int),t.need⟩) (Scan.rows T W.robot W.holes) n := by
          rw [← eqt]
          exact run
        obtain ⟨m,ml,mr⟩ := omit_need_same g'
        exact ⟨tt,p',f,offinit,⟨m,by omega,mr⟩,by omega⟩
 
#print axioms child_mem
#print axioms init_offer_sound
#print axioms init_budget_iff
theorem legal_capacity_af {r : Layer} {v : State} {p : Pick} {x : Int}
    (g : LegalAF r v p x) :
    key v≤(targets r:Int)+key (out r v p x) ∧
    v.b≤(holes r:Int)+(out r v p x).b := by
  have a := g.use
  have b := g.parking
  have c := g.capacity
  have l := g.valid.2.1
  unfold key targets holes out balance
  simp only [Int.natCast_add,Int.max_def]
  repeat' first | omega | split

theorem run_capacity_af {v : State} {rs : List Layer} {n : Int} (g : GreedyRun v rs n) :
    key v≤((rs.map targets).sum:Int) ∧ v.b≤((rs.map holes).sum:Int) := by
  induction g with
  | nil e =>
    obtain ⟨a,l,b⟩ := e
    simp [key,a,l,b]
  | cons h tail ih =>
    have q := legal_capacity_af h
    simp only [List.map_cons,List.sum_cons,Int.natCast_add]
    omega

theorem offer_debt_width {T : RootedTree} {s : Nat} {A : Holes} {t : EntryState} {n : Nat}
    (off : ArithmeticOffer T s A t n)
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    ∃ b : Nat, t.b=-(b:Int) ∧ b≤2 ∧ t.a+t.l≤(rearPoints T s A).length+b := by
  obtain ⟨d,y,h,H,p,P,c,r,e,pk,low,cap,neg,⟨q,W,i,m,na,nl,nc,_⟩,bill⟩ := off.real vs ns va ha
  obtain ⟨ax,vh,span⟩ := e.axis vs ns va ha
  have le := rear_width ax vh (m.build ax pk vh span low t.a t.l)
  rw [na,nl,nc,← entry_volume e vs ns ha] at le
  exact ⟨c,neg,cap,le⟩

theorem initial_width {T : RootedTree} {s : Nat} {A : Holes} {t : EntryState} {n : Nat}
    (off : ArithmeticOffer T s A t n)
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    key (initial t)≤((rearPoints T s A).length:Int)+2 ∧
    (initial t).b≤2 := by
  obtain ⟨b,hb,bc,cap⟩ := offer_debt_width off vs ns va ha
  have eq : t=⟨t.a,t.l,-(b:Int),t.need⟩ := by cases t; simp_all
  rw [eq,code_initial]
  simp [key,probeFlag]
  repeat' first | omega | split

def FullLabel (G : Scan.Adj T) (s : Nat) (A : Holes) (v : Label) : Prop :=
  ∃ t p, InitOffer G s A t p ∧ v.v=initial t ∧ v.c=p

def InBounds (T : RootedTree) (s : Nat) (A : Holes) (v : Label) : Prop :=
  key v.v≤((rearPoints T s A).length:Int)+2 ∧ key v.v≤((Scan.rows T s A).map targets).sum ∧
  v.v.b≤2 ∧ v.v.b≤((Scan.rows T s A).map holes).sum

def LabelInitBudget (G : Scan.Adj T) (W : World) (B : Nat) :=
  ∃ v, FullLabel G W.robot W.holes v ∧ InBounds T W.robot W.holes v ∧
    ∃ n, GreedyRun v.v (Scan.rows T W.robot W.holes) n ∧ v.c+n+T.dep W.robot≤(B:Int)

theorem greedy_nonnegative {v : State} {rs : List Layer} {n : Int} (g : GreedyRun v rs n) : 0≤n := by
  induction g with
  | nil => omega
  | cons h tail ih =>
    have o := out_valid h
    obtain ⟨a,l,b⟩ := o
    unfold cut
    omega

theorem label_init_iff (G : Scan.Adj T) {W : World}
    (vs : T.valid W.robot) (ns : W.robot≠T.root) (va : ValidHoles T.cutTree W.holes)
    (ha : W.holes W.robot=true) (B : Nat) :
    LabelInitBudget G W B ↔ InitBudget G W B := by
  constructor
  · rintro ⟨v,⟨t,p,off,e,c⟩,bd,n,g,le⟩
    rw [e] at g
    have f := greedy_nonnegative g
    refine ⟨t,p,n.toNat,off,⟨n,by omega,g⟩,by omega⟩
  · rintro ⟨t,p,f,off,⟨n,le,g⟩,b⟩
    let v := Label.mk (initial t) p
    have a := (code_offer_iff vs ns va ha).mp (init_offer_sound G vs ns off)
    have i := initial_width a vs ns va ha
    have r := run_capacity_af g
    exact ⟨v,⟨t,p,off,rfl,rfl⟩,⟨i.1,r.1,i.2,r.2⟩,n,g,by dsimp [v]; omega⟩

#print axioms legal_capacity_af
#print axioms run_capacity_af
#print axioms offer_debt_width
#print axioms initial_width
#print axioms label_init_iff
theorem full_label_nonneg {G : Scan.Adj T} {s : Nat} {A : Holes} {v : Label}
    (h : FullLabel G s A v) : 0≤v.c := by
  obtain ⟨t,p,off,e,c⟩ := h
  omega

theorem min_full_label {G : Scan.Adj T} {s : Nat} {A : Holes} {v : Label}
    (h : FullLabel G s A v) :
    ∃ u, FullLabel G s A u ∧ u.v=v.v ∧ u.c≤v.c ∧
      ∀ w, FullLabel G s A w → w.v=u.v→u.c≤w.c := by
  let P := fun p : Nat => FullLabel G s A ⟨v.v,p⟩
  have nn := full_label_nonneg h
  have ce : (v.c.toNat:Int)=v.c := by omega
  have hh : P v.c.toNat := by
    unfold P
    have eq : Label.mk v.v (v.c.toNat:Int)=v := by cases v; simp_all
    rw [eq]
    exact h
  obtain ⟨m,hm,min⟩ := Scan.min_price hh
  refine ⟨⟨v.v,m⟩,hm,rfl,?_,?_⟩
  · have e := min _ hh
    change (m:Int)≤v.c
    omega
  · intro w hw he
    have non := full_label_nonneg hw
    have wi : P w.c.toNat := by
      unfold P
      have eq : Label.mk v.v (w.c.toNat:Int)=w := by
        cases w
        simp only at non
        simp only [Label.mk.injEq]
        exact ⟨he.symm,by omega⟩
      rw [eq]
      exact hw
    have := min _ wi
    change (m:Int)≤w.c
    omega

def BestInitLabel (G : Scan.Adj T) (s : Nat) (A : Holes) (v : Label) :=
  FullLabel G s A v ∧ InBounds T s A v ∧
    ∀ w, FullLabel G s A w → w.v=v.v→v.c≤w.c

def BestLabelBudget (G : Scan.Adj T) (W : World) (B : Nat) :=
  ∃ v, BestInitLabel G W.robot W.holes v ∧
    ∃ n, GreedyRun v.v (Scan.rows T W.robot W.holes) n ∧ v.c+n+T.dep W.robot≤(B:Int)

theorem best_init_iff (G : Scan.Adj T) (W : World) (B : Nat) :
    BestLabelBudget G W B ↔ LabelInitBudget G W B := by
  constructor
  · rintro ⟨v,⟨h,bd,_⟩,n,g,le⟩
    exact ⟨v,h,bd,n,g,le⟩
  · rintro ⟨v,h,bd,n,g,le⟩
    obtain ⟨u,hu,eq,hc,minimum⟩ := min_full_label h
    have b : InBounds T W.robot W.holes u := by
      unfold InBounds at bd ⊢
      rw [eq]
      exact bd
    exact ⟨u,⟨hu,b,minimum⟩,n,by rwa [eq],by omega⟩

theorem solves_init_best {G : Scan.Adj T} {W : World}
    (vs : T.valid W.robot) (ns : W.robot≠T.root) (va : ValidHoles T.cutTree W.holes)
    (ha : W.holes W.robot=true) (B : Nat) :
    SolvesWithin T W B ↔ BestLabelBudget G W B := by
  rw [best_init_iff,label_init_iff G vs ns va ha,init_budget_iff G vs ns va ha,
    code_budget_iff vs ns va ha,solves_af_iff vs va ha]
  simp [ns]

#print axioms min_full_label
#print axioms best_init_iff
#print axioms solves_init_best
def signedCollect (G : Scan.Adj T) (A : Holes) : Nat→Nat→Nat→List Int
  | 0,_,_ => []
  | k+1,u,d => (if A u then -(d:Int) else (d:Int))::
      (G.kids u).flatMap (fun y=>signedCollect G A k y (d+1))

def negatives (xs : List Nat) := xs.map (fun x : Nat=>-(x:Int))
def positives (xs : List Nat) := xs.map Int.ofNat

theorem flatMap_pair_perm {α β : Type} (xs : List α) (a b : α→List β) :
    (xs.flatMap (fun x=>a x++b x)).Perm (xs.flatMap a++xs.flatMap b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    have p := ih.append_left (a x++b x)
    have q : ((a x++b x)++(xs.flatMap a++xs.flatMap b)).Perm
        ((a x++xs.flatMap a)++(b x++xs.flatMap b)) := by
      simp only [List.append_assoc]
      have p : (b x++xs.flatMap a).Perm (xs.flatMap a++b x) := List.perm_append_comm
      simpa [List.append_assoc] using (p.append_right (xs.flatMap b)).append_left (a x)
    exact p.trans q

theorem flatMap_congr_perm {α β : Type} (xs : List α) (a b : α→List β)
    (h : ∀ x∈xs, (a x).Perm (b x)) :
    (xs.flatMap a).Perm (xs.flatMap b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (h x (by simp)).append (ih (fun y hy=>h y (by simp [hy])))

theorem signed_collect_perm (G : Scan.Adj T) (A : Holes) (k u d : Nat) :
    (signedCollect G A k u d).Perm (negatives (G.collect A k u d)++positives (G.collect (fun x=>!A x) k u d)) := by
  induction k generalizing u d with
  | zero => rfl
  | succ k ih =>
    let a := fun y=>negatives (G.collect A k y (d+1))
    let b := fun y=>positives (G.collect (fun x=>!A x) k y (d+1))
    have e := (flatMap_congr_perm (G.kids u) (fun y=>signedCollect G A k y (d+1))
       (fun y=>a y++b y) (fun y _=>ih y (d+1))).trans (flatMap_pair_perm (G.kids u) a b)
    rw [signedCollect,Adj.collect,Adj.collect]
    cases h : A u <;> simp [h,negatives,positives,List.map_flatMap,List.map_append]
    · have ee := e.cons (d:Int)
      have p : ((d:Int)::(G.kids u).flatMap a++(G.kids u).flatMap b).Perm
         ((G.kids u).flatMap a++((d:Int)::(G.kids u).flatMap b)) :=
        (List.perm_middle (a:=(d:Int)) (l₁:=(G.kids u).flatMap a) (l₂:=(G.kids u).flatMap b)).symm
      simpa [a,b,negatives,positives,List.cons_append] using ee.trans p
    · simpa [a,b,negatives,positives,List.cons_append] using e.cons (-(d:Int))

theorem collect_pos (G : Scan.Adj T) (A : Holes) (k u d : Nat) (hd : 0<d) :
    ∀ x∈G.collect A k u d, 0<x := by
  induction k generalizing u d with
  | zero => simp [Adj.collect]
  | succ k ih =>
    intro x hx
    rw [Adj.collect,List.mem_append] at hx
    rcases hx with h|h
    · split at h
      · have e : x=d := by simpa using h
        omega
      · simp at h
    · obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp h
      exact ih y (d+1) (by omega) x hy

def signedSide (G : Scan.Adj T) (A : Holes) (u : Nat) :=
   (G.kids u).flatMap (fun y=>signedCollect G A T.vertices.length y 1)

def signedPeer (G : Scan.Adj T) (A : Holes) (u y : Nat) :=
   (G.peers u y).flatMap (fun z=>signedCollect G A T.vertices.length z 1)

theorem signed_side_perm (G : Scan.Adj T) (A : Holes) (u : Nat) :
    (signedSide G A u).Perm (negatives (G.sideDepths A u)++positives (G.sideDepths (fun x=>!A x) u)) := by
  unfold signedSide Adj.sideDepths negatives positives
  rw [List.map_flatMap,List.map_flatMap]
  exact (flatMap_congr_perm _ _ _ (fun y _=>signed_collect_perm G A _ y 1)).trans
    (flatMap_pair_perm _ _ _)

theorem signed_peer_perm (G : Scan.Adj T) (A : Holes) (u y : Nat) :
    (signedPeer G A u y).Perm (negatives (G.peerDepths A u y)++positives (G.peerDepths (fun x=>!A x) u y)) := by
  unfold signedPeer Adj.peerDepths negatives positives
  rw [List.map_flatMap,List.map_flatMap]
  exact (flatMap_congr_perm _ _ _ (fun y _=>signed_collect_perm G A _ y 1)).trans
    (flatMap_pair_perm _ _ _)

#print axioms signed_collect_perm
#print axioms collect_pos
#print axioms signed_side_perm
#print axioms signed_peer_perm
def signedOrder (xs : List Int) := xs.mergeSort (fun a b=>decide (a≤b))

theorem signedOrder_perm (xs : List Int) : (signedOrder xs).Perm xs := List.mergeSort_perm _ _
theorem signedOrder_sorted (xs : List Int) : (signedOrder xs).Pairwise (fun a b=>a≤b) := by
  apply List.Pairwise.imp (fun h=>of_decide_eq_true h)
  exact List.sorted_mergeSort (le:=fun a b : Int=>decide (a≤b)) (by simp; omega) (by simp; omega) xs

theorem side_free_pos (G : Scan.Adj T) (A : Holes) (u : Nat) :
    ∀ x∈G.sideDepths A u, 0<x := by
  intro x h
  obtain ⟨y,_,m⟩ := List.mem_flatMap.mp h
  exact collect_pos G A _ y 1 (by decide) x m

theorem peer_free_pos (G : Scan.Adj T) (A : Holes) (u y : Nat) :
    ∀ x∈G.peerDepths A u y, 0<x := by
  intro x h
  obtain ⟨z,_,m⟩ := List.mem_flatMap.mp h
  exact collect_pos G A _ z 1 (by decide) x m

theorem signed_side_eq (G : Scan.Adj T) (A : Holes) (u : Nat) :
    signedOrder (signedSide G A u)=
      signedDepth (ordered (G.sideDepths A u)) (ordered (G.sideDepths (fun x=>!A x) u)) := by
  apply signed_sorted_unique (nearest_order _ _) (nearest_order _ _) (signedOrder_sorted _)
  exact ((signedOrder_perm _).trans (signed_side_perm G A u)).trans
    ((((nearest_perm id _).map (fun x : Nat=>-(x:Int))).append ((nearest_perm id _).map Int.ofNat))).symm

theorem signed_peer_eq (G : Scan.Adj T) (A : Holes) (u y : Nat) :
    signedOrder (signedPeer G A u y)=
      signedDepth (ordered (G.peerDepths A u y)) (ordered (G.peerDepths (fun x=>!A x) u y)) := by
  apply signed_sorted_unique (nearest_order _ _) (nearest_order _ _) (signedOrder_sorted _)
  exact ((signedOrder_perm _).trans (signed_peer_perm G A u y)).trans
    ((((nearest_perm id _).map (fun x : Nat=>-(x:Int))).append ((nearest_perm id _).map Int.ofNat))).symm

theorem signed_free_side (G : Scan.Adj T) (A : Holes) (u : Nat) :
    freePrefix (signedOrder (signedSide G A u))=(G.sideDepths A u).length := by
  rw [signed_side_eq,freePrefix_eq]
  · exact (nearest_perm id _).length_eq
  · intro x h
    exact side_free_pos G A u x ((nearest_perm id _).mem_iff.mp h)

theorem signed_free_peer (G : Scan.Adj T) (A : Holes) (u y : Nat) :
    freePrefix (signedOrder (signedPeer G A u y))=(G.peerDepths A u y).length := by
  rw [signed_peer_eq,freePrefix_eq]
  · exact (nearest_perm id _).length_eq
  · intro x h
    exact peer_free_pos G A u y x ((nearest_perm id _).mem_iff.mp h)

theorem signed_take_side (G : Scan.Adj T) (A : Holes) (u m : Nat) :
    signedTake (signedOrder (signedSide G A u)) m=
      cppAdjust (ordered (G.sideDepths A u)) (ordered (G.sideDepths (fun x=>!A x) u)) m := by
  rw [signed_side_eq,signedTake_eq]
  · intro x h
    exact side_free_pos G A u x ((nearest_perm id _).mem_iff.mp h)
  · exact nearest_order _ _

theorem signed_take_peer (G : Scan.Adj T) (A : Holes) (u y m : Nat) :
    signedTake (signedOrder (signedPeer G A u y)) m=
      cppAdjust (ordered (G.peerDepths A u y)) (ordered (G.peerDepths (fun x=>!A x) u y)) m := by
  rw [signed_peer_eq,signedTake_eq]
  · intro x h
    exact peer_free_pos G A u y x ((nearest_perm id _).mem_iff.mp h)
  · exact nearest_order _ _

#print axioms signed_side_eq
#print axioms signed_peer_eq
#print axioms signed_free_side
#print axioms signed_free_peer
#print axioms signed_take_side
#print axioms signed_take_peer
def afArm (G : Scan.Adj T) (A : Holes) (y : Nat) := signedOrder (signedSide G A y)
def afPeer (G : Scan.Adj T) (A : Holes) (u y : Nat) := signedOrder (signedPeer G A u y)
def afOther (G : Scan.Adj T) (A : Holes) (s y d : Nat) : List Nat :=
  if d=0 then [] else
    let xs := afPeer G A s (ascent T y d)
    (signedTake xs (freePrefix xs)).2

theorem afOther_eq (G : Scan.Adj T) (A : Holes) (s y d : Nat) :
    afOther G A s y d=G.otherDepths A s y d := by
  unfold afOther Adj.otherDepths
  split
  · rfl
  · simp [afPeer,signed_free_peer,signed_take_peer,cppAdjust]
    have len : (ordered (G.peerDepths A s (ascent T y d))).length=
        (G.peerDepths A s (ascent T y d)).length := (nearest_perm _ _).length_eq
    rw [show (ordered (G.peerDepths A s (ascent T y d))).length=(G.peerDepths A s (ascent T y d)).length from len]
    simp

def afPrepared (G : Scan.Adj T) (A : Holes) (s : Nat) (f : ForkInput) : Bins :=
  let d := f.h-1
  let peer := afPeer G A (ascent T f.y 1) f.y
  let arm := afArm G A f.y
  let other := afOther G A s f.y d
  ⟨(signedTake peer f.g).2,other,1::((signedTake arm (f.m-1)).2.map (·+1))⟩

theorem afPrepared_eq (G : Scan.Adj T) {s : Nat} {A : Holes} {f : ForkInput}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (ar : ArithmeticFork T s A f.need f.y f.h f.m f.g f.base) :
    afPrepared G A s f=forkDepths T A f.y s f.h f.m f.g := by
  obtain ⟨d,H,p,e,pos,_,ch⟩ := ar.entry vs ns
  obtain ⟨ax,_,_⟩ := e.axis vs ns va ha
  have hp : f.h-1+1=f.h := by omega
  have ax' : Axis T f.y s (f.h-1+1) := hp.symm ▸ ax
  have vb := (G.actual_bins ax' ch).2
  rw [hp] at vb
  dsimp only [afPrepared,afPeer,afArm]
  rw [signed_take_peer,signed_take_side,afOther_eq]
  exact vb

def afPrepareFee (G : Scan.Adj T) (A : Holes) (f : ForkInput) :=
  (signedTake (afPeer G A (ascent T f.y 1) f.y) f.g).1+
  (signedTake (afArm G A f.y) (f.m-1)).1

theorem afPrepareFee_eq (G : Scan.Adj T) {s : Nat} {A : Holes} {f : ForkInput}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (ar : ArithmeticFork T s A f.need f.y f.h f.m f.g f.base) :
    afPrepareFee G A f=adjustPrice T A (ascent T f.y 1) f.y f.m f.g := by
  obtain ⟨d,H,p,e,pos,_,ch⟩ := ar.entry vs ns
  obtain ⟨ax,_,_⟩ := e.axis vs ns va ha
  have hp : f.h-1+1=f.h := by omega
  have ax' : Axis T f.y s (f.h-1+1) := hp.symm ▸ ax
  have vb := (G.actual_bins ax' ch).1
  unfold afPrepareFee afPeer afArm
  rw [signed_take_peer,signed_take_side]
  exact vb

#print axioms afOther_eq
#print axioms afPrepared_eq
#print axioms afPrepareFee_eq
theorem afPeer_length (G : Scan.Adj T) (A : Holes) (u y : Nat) :
    (afPeer G A u y).length=(G.vectors A u y).sizeG := by
  unfold afPeer
  rw [signed_peer_eq]
  simp [signedDepth,Vectors.sizeG,Adj.vectors]

def afOtherSize (G : Scan.Adj T) (A : Holes) (s y d : Nat) :=
  if d=0 then 0 else (afPeer G A s (ascent T y d)).length

theorem afOtherSize_eq (G : Scan.Adj T) (A : Holes) (s y d : Nat) :
    afOtherSize G A s y d=G.otherSize A s y d := by
  unfold afOtherSize Adj.otherSize
  split
  · rfl
  · exact afPeer_length _ _ _ _

def afAllowed (G : Scan.Adj T) (A : Holes) (s : Nat) (f : ForkInput) (r z : Pay) :=
  (r≠NONE→0<(afPeer G A (ascent T f.y 1) f.y).length) ∧
  (z≠NONE→0<afOtherSize G A s f.y (f.h-1)) ∧
  (r=Y→f.h≠1) ∧ (z=Y→r≠NONE)

theorem afAllowed_eq (G : Scan.Adj T) {s : Nat} {A : Holes} {f : ForkInput}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (ar : ArithmeticFork T s A f.need f.y f.h f.m f.g f.base) (r z : Pay) :
    afAllowed G A s f r z↔allowed T f.y f.h r z := by
  obtain ⟨d,H,p,e,pos,_,_⟩ := ar.entry vs ns
  obtain ⟨ax,_,_⟩ := e.axis vs ns va ha
  have hp : f.h-1+1=f.h := by omega
  have ax' : Axis T f.y s (f.h-1+1) := hp.symm ▸ ax
  have eq := G.allowed_spec A ax' r z
  rw [hp] at eq
  rw [←eq]
  unfold afAllowed cppAllowed
  rw [afPeer_length,afOtherSize_eq]
  constructor
  · rintro ⟨a,b,c,d⟩
    refine ⟨a,fun h=>⟨?_,b h⟩,fun h=>by have := c h; omega,d⟩
    have x := b h
    unfold Adj.otherSize at x
    split at x <;> omega
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,fun h=>(b h).2,fun h=>by have := c h; omega,d⟩

#print axioms afPeer_length
#print axioms afOtherSize_eq
#print axioms afAllowed_eq
def RawOffer (G : Scan.Adj T) (s : Nat) (A : Holes) (t : EntryState) (p : Nat) : Prop :=
  (t.need=false ∧ t.a=0 ∧ t.b=0 ∧ t.l≤(rearPoints T s A).length ∧
    p=DirectCodePrice T s A t.l) ∨
  ∃ f∈afInputs G s A, ∃ r z,
    t.need=f.need ∧ t.b= -(payFront r z:Int) ∧ afAllowed G A s f r z ∧
    let v := afPrepared G A s f
    v.fits (payCounts r z) ∧ t.a≤(codeImmediate v f.h r z).length ∧
    t.l≤lockLen f.h r z+(codeLockedTail v f.h r z).length ∧
    (p:Int)=codeBase v f.h f.base r z t.a+codeLockFee v f.h r z t.l

theorem raw_offer_iff (G : Scan.Adj T) {s : Nat} {A : Holes} {t : EntryState} {p : Nat}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    RawOffer G s A t p↔InitOffer G s A t p := by
  constructor
  · rintro (d|⟨f,m,r,z,hn,hb,ok,fit,ca,cl,eq⟩)
    · exact Or.inl d
    · have ar := afInput_sound G vs ns m
      have e := afPrepared_eq G vs ns va ha ar
      simp only [e] at fit ca cl eq
      exact Or.inr ⟨f,m,r,z,hn,hb,(afAllowed_eq G vs ns va ha ar r z).mp ok,fit,ca,cl,eq⟩
  · rintro (d|⟨f,m,r,z,hn,hb,ok,fit,ca,cl,eq⟩)
    · exact Or.inl d
    · have ar := afInput_sound G vs ns m
      have e := afPrepared_eq G vs ns va ha ar
      simp only [←e] at fit ca cl eq
      exact Or.inr ⟨f,m,r,z,hn,hb,(afAllowed_eq G vs ns va ha ar r z).mpr ok,fit,ca,cl,eq⟩

def RawLabel (G : Scan.Adj T) (s : Nat) (A : Holes) (v : Label) :=
  ∃ t p, RawOffer G s A t p ∧ v.v=initial t ∧ v.c=p

theorem raw_label_iff (G : Scan.Adj T) {s : Nat} {A : Holes} {v : Label}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    RawLabel G s A v↔FullLabel G s A v := by
  unfold RawLabel FullLabel
  simp [raw_offer_iff G vs ns va ha]

def ShortSource (G : Scan.Adj T) (s : Nat) (A : Holes) (L a b : Nat) (c : Int) :=
  ∃ f∈afInputs G s A, ∃ r z i,
    afAllowed G A s f r z ∧
    let v := afPrepared G A s f
    let q := probeFlag f.need (payFront r z)
    v.fits (payCounts r z) ∧ i≤(codeImmediate v f.h r z).length ∧
    L=lockLen f.h r z ∧ a=i+q ∧ b=payFront r z+q ∧
    c=codeBase v f.h f.base r z i

def LongSource (G : Scan.Adj T) (s : Nat) (A : Holes) (a l b : Nat) (c : Int) :=
  ∃ f∈afInputs G s A, ∃ i j,
    0<j ∧
    let v := afPrepared G A s f
    let q := probeFlag f.need 0
    i≤(codeImmediate v f.h NONE NONE).length ∧
    j≤(codeLockedTail v f.h NONE NONE).length ∧
    a=i+q ∧ l=lockLen f.h NONE NONE+j ∧ b=q ∧
    c=codeBase v f.h f.base NONE NONE i+
      (lockLen f.h NONE NONE*(lockLen f.h NONE NONE+1)/2:Nat)+j+
      bill (codeLockedTail v f.h NONE NONE) j

def ESource (G : Scan.Adj T) (s : Nat) (A : Holes) (a l b : Nat) (c : Int) :=
  (a=0 ∧ b=0 ∧ l≤(rearPoints T s A).length ∧ c=DirectCodePrice T s A l) ∨
  (∃ L price, l≤L ∧ ShortSource G s A L a b price ∧ c=price+(l*(l+1)/2:Nat)) ∨
  LongSource G s A a l b c

theorem no_pay_tail {v : Bins} {h j : Nat} {r z : Pay}
    (p : 0<j) (q : j≤(codeLockedTail v h r z).length) : r=NONE ∧ z=NONE := by
  apply Classical.byContradiction
  intro h
  simp [codeLockedTail,h] at q
  omega

theorem ESource_of_raw (G : Scan.Adj T) {s : Nat} {A : Holes} {v : Label}
    (h : RawLabel G s A v) :
    ∃ a l b : Nat, v.v=⟨a,l,b⟩ ∧ ESource G s A a l b v.c := by
  obtain ⟨t,p,off,e,c⟩ := h
  rcases off with ⟨need,aa,bb,cap,price⟩|⟨f,m,r,z,hn,hb,ok,fit,ca,cl,eq⟩
  · refine ⟨0,t.l,0,?_,Or.inl ⟨rfl,rfl,cap,by omega⟩⟩
    have et : t=⟨0,t.l,0,false⟩ := by cases t; simp_all
    rw [e,et,direct_initial]
    rfl
  · let q := probeFlag f.need (payFront r z)
    let a := t.a+q
    let b := payFront r z+q
    let bins := afPrepared G A s f
    have et : t=⟨t.a,t.l,-(payFront r z:Int),f.need⟩ := by cases t; simp_all
    refine ⟨a,t.l,b,?_,?_⟩
    · rw [e,et,code_initial]
    · by_cases short : t.l≤lockLen f.h r z
      · right; left
        refine ⟨lockLen f.h r z,codeBase bins f.h f.base r z t.a,short,?_,?_⟩
        · exact ⟨f,m,r,z,t.a,ok,fit,ca,rfl,rfl,rfl,rfl⟩
        · dsimp [bins]
          dsimp only [codeLockFee] at eq
          rw [if_pos short] at eq
          omega
      · right; right
        have jp : 0<t.l-lockLen f.h r z := by omega
        have jcap : t.l-lockLen f.h r z≤(codeLockedTail bins f.h r z).length := by dsimp [bins]; omega
        obtain ⟨rr,zz⟩ := no_pay_tail jp jcap
        subst r z
        refine ⟨f,m,t.a,t.l-lockLen f.h NONE NONE,jp,ca,jcap,?_,?_,?_,?_⟩
        · rfl
        · omega
        · simp [b,q,payFront,Pay.hit]
        · dsimp only [codeLockFee] at eq
          rw [if_neg short] at eq
          omega

#print axioms raw_offer_iff
#print axioms raw_label_iff
#print axioms ESource_of_raw
theorem raw_from_ESource (G : Scan.Adj T) {s : Nat} {A : Holes} {a l b : Nat} {c : Int}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (h : ESource G s A a l b c) :
    RawLabel G s A ⟨⟨a,l,b⟩,c⟩ := by
  rcases h with ⟨rfl,rfl,cap,eq⟩|⟨L,price,ll,⟨f,m,r,z,i,ok,fit,ca,rfl,aa,bb,ec⟩,value⟩|
      ⟨f,m,i,j,jp,ca,jc,aa,lc,bb,ec⟩
  · exact ⟨⟨0,l,0,false⟩,DirectCodePrice T s A l,Or.inl ⟨rfl,rfl,rfl,cap,rfl⟩,
      (direct_initial l).symm,eq⟩
  · let v := afPrepared G A s f
    let t := EntryState.mk i l (-(payFront r z:Int)) f.need
    have ar := afInput_sound G vs ns m
    have eq := afPrepared_eq G vs ns va ha ar
    have ok' := (afAllowed_eq G vs ns va ha ar r z).mp ok
    obtain ⟨_,_,_,_,pos,_,_⟩ := ar.entry vs ns
    have hz : z≠NONE→1<f.h := fun h=>(ok'.2.1 h).1
    have adm := (code_admissible v f.h r z i l (by omega) hz).mpr ⟨fit,ca,by dsimp [v]; omega⟩
    rw [show v=forkDepths T A f.y s f.h f.m f.g from eq] at adm
    let p := entryPrice (forkDepths T A f.y s f.h f.m f.g) f.h f.base r z i l
    have fee := code_fork_fee ar vs ns va ha ok' adm
    have e : (p:Int)=codeBase v f.h f.base r z i+codeLockFee v f.h r z l := by
      dsimp [p,v]
      rw [eq]
      exact fee
    refine ⟨t,p,Or.inr ⟨f,m,r,z,rfl,rfl,ok,fit,ca,by exact Nat.le_trans ll (Nat.le_add_right _ _),e⟩,?_,?_⟩
    · dsimp [t]
      rw [code_initial,aa,bb]
    · dsimp [codeLockFee] at e
      rw [if_pos ll] at e
      change c=(p:Int)
      dsimp [v] at e
      omega
  · let v := afPrepared G A s f
    let t := EntryState.mk i l 0 f.need
    have ar := afInput_sound G vs ns m
    have eq := afPrepared_eq G vs ns va ha ar
    have ok : afAllowed G A s f NONE NONE := by simp [afAllowed]
    have ok' := (afAllowed_eq G vs ns va ha ar NONE NONE).mp ok
    obtain ⟨_,_,_,_,pos,_,_⟩ := ar.entry vs ns
    have fit : v.fits (payCounts NONE NONE) := by simp [Bins.fits,payCounts,Pay.hit]
    have cl : l≤lockLen f.h NONE NONE+(codeLockedTail v f.h NONE NONE).length := by dsimp [v]; omega
    have adm := (code_admissible v f.h NONE NONE i l (by omega) (by simp)).mpr ⟨fit,ca,cl⟩
    rw [show v=forkDepths T A f.y s f.h f.m f.g from eq] at adm
    let p := entryPrice (forkDepths T A f.y s f.h f.m f.g) f.h f.base NONE NONE i l
    have fee := code_fork_fee ar vs ns va ha ok' adm
    have e : (p:Int)=codeBase v f.h f.base NONE NONE i+codeLockFee v f.h NONE NONE l := by
      dsimp [p,v]
      rw [eq]
      exact fee
    refine ⟨t,p,Or.inr ⟨f,m,NONE,NONE,rfl,rfl,ok,fit,ca,cl,e⟩,?_,?_⟩
    · dsimp [t]
      have z : initial ⟨i,l,0,f.need⟩=⟨(i+probeFlag f.need 0:Nat),l,(probeFlag f.need 0:Nat)⟩ := by
        simpa using code_initial i l 0 f.need
      rw [z,aa,bb]
    · have big : ¬l≤lockLen f.h NONE NONE := by omega
      have diff : l-lockLen f.h NONE NONE=j := by omega
      dsimp only [codeLockFee] at e
      rw [if_neg big,diff] at e
      change c=(p:Int)
      dsimp [v] at e
      omega

theorem ESource_exact (G : Scan.Adj T) {s : Nat} {A : Holes} {a l b : Nat} {c : Int}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    ESource G s A a l b c↔RawLabel G s A ⟨⟨a,l,b⟩,c⟩ := by
  constructor
  · exact raw_from_ESource G vs ns va ha
  · intro h
    obtain ⟨a',l',b',e,src⟩ := ESource_of_raw G h
    simp at e
    obtain ⟨aa,ll,bb⟩ := e
    have aa' : a=a' := by omega
    have ll' : l=l' := by omega
    have bb' : b=b' := by omega
    simpa [aa',ll',bb'] using src

#print axioms raw_from_ESource
#print axioms ESource_exact
def EBest (G : Scan.Adj T) (s : Nat) (A : Holes) (a l b : Nat) (c : Int) :=
  ESource G s A a l b c ∧ InBounds T s A ⟨⟨a,l,b⟩,c⟩ ∧
    ∀ p, ESource G s A a l b p→c≤p

def EBudget (G : Scan.Adj T) (W : World) (B : Nat) :=
  ∃ a l b : Nat, ∃ c n : Int, EBest G W.robot W.holes a l b c ∧
    GreedyRun ⟨a,l,b⟩ (Scan.rows T W.robot W.holes) n ∧ c+n+T.dep W.robot≤(B:Int)

theorem EBest_exact (G : Scan.Adj T) {s : Nat} {A : Holes} {a l b : Nat} {c : Int}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    EBest G s A a l b c↔BestInitLabel G s A ⟨⟨a,l,b⟩,c⟩ := by
  constructor
  · rintro ⟨h,bd,low⟩
    refine ⟨(raw_label_iff G vs ns va ha).mp ((ESource_exact G vs ns va ha).mp h),bd,?_⟩
    intro w hw he
    obtain ⟨a',l',b',e,src⟩ := ESource_of_raw G ((raw_label_iff G vs ns va ha).mpr hw)
    rw [he] at e
    simp at e
    obtain ⟨aa,ll,bb⟩ := e
    have eq : a=a' ∧ l=l' ∧ b=b' := by omega
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact low w.c src
  · rintro ⟨h,bd,low⟩
    refine ⟨(ESource_exact G vs ns va ha).mpr ((raw_label_iff G vs ns va ha).mpr h),bd,?_⟩
    intro p hp
    exact low ⟨⟨a,l,b⟩,p⟩ ((raw_label_iff G vs ns va ha).mp ((ESource_exact G vs ns va ha).mp hp)) rfl

theorem EBudget_exact (G : Scan.Adj T) {W : World}
    (vs : T.valid W.robot) (ns : W.robot≠T.root) (va : ValidHoles T.cutTree W.holes)
    (ha : W.holes W.robot=true) (B : Nat) :
    EBudget G W B↔BestLabelBudget G W B := by
  constructor
  · rintro ⟨a,l,b,c,n,h,g,le⟩
    exact ⟨⟨⟨a,l,b⟩,c⟩,(EBest_exact G vs ns va ha).mp h,n,g,le⟩
  · rintro ⟨v,h,n,g,le⟩
    obtain ⟨a,l,b,e,src⟩ := ESource_of_raw G ((raw_label_iff G vs ns va ha).mpr h.1)
    have ee : v=⟨⟨a,l,b⟩,v.c⟩ := by cases v; simp_all
    rw [ee] at h g le
    exact ⟨a,l,b,v.c,n,(EBest_exact G vs ns va ha).mpr h,g,le⟩

theorem solves_E_init (G : Scan.Adj T) {W : World}
    (vs : T.valid W.robot) (ns : W.robot≠T.root) (va : ValidHoles T.cutTree W.holes)
    (ha : W.holes W.robot=true) (B : Nat) :
    SolvesWithin T W B↔EBudget G W B :=
  (solves_init_best vs ns va ha B).trans (EBudget_exact G vs ns va ha B).symm

#print axioms EBest_exact
#print axioms EBudget_exact
#print axioms solves_E_init
end P2775Temporal.AFBridge