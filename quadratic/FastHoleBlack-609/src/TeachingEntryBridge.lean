import TeachingInitialDelete
namespace TeachingEntryBridge
open P2775Temporal P2775Tree P2775Staged P2775Concrete P2775Matching
open P2775Temporal.AFBridge P2775Temporal.Scan
open TeachingOffer TeachingPrice TeachingBridge TeachingRunBridge

def realDirect (G:Scan.Adj T) (A:Holes) (s:Nat):Spec:=
  ⟨.direct,0,0,0,0,[],G.sideDepths A s⟩

theorem real_direct_good (G:Scan.Adj T) (A:Holes) (s J:Nat)
    (cap:J≤(G.sideDepths A s).length):
    Good (realDirect G A s) 0 J 0:=by
  constructor
  · simp [Shape,realDirect]
    exact side_free_pos G A s
  · simp [realDirect]
  · exact cap
  · simp [realDirect]
  · simp [realBranch,realDirect]
  · simp [realDirect]
  · simp [far,realDirect]

theorem bill_zero_cons (xs:List Nat) (j:Nat) (cap:j≤xs.length):
    bill (0::xs) (j+1)=bill xs j:=by
  let ys:=nearest id xs
  have ysPerm:ys.Perm xs:=nearest_perm _ _
  have ysOrd:ys.Pairwise (fun a b=>a≤b):=nearest_order _ _
  have ord:(0::ys).Pairwise (fun a b=>a≤b):=by simp [ysOrd]
  have p:(0::ys).Perm (0::xs):=ysPerm.cons _
  have e:=sorted_bill ord p (k:=j+1) (by simp;omega)
  have f:=sorted_bill ysOrd ysPerm cap
  rw [←e,←f]
  simp [weight,List.take_succ_cons]

theorem direct_price_seed (G:Scan.Adj T) {s J:Nat} {A:Holes} 
    (vs:T.valid s) (ns:s≠T.root) (ha:A s=true) (cap:J≤(G.sideDepths A s).length):
    exactSeed ⟨0,J+1,0,false⟩ (DirectCodePrice T s A (J+1))=
      TeachingPrice.shift (seed (realDirect G A s) 0 J 0) 1 0:=by
  have p:=G.base_perm vs ns ha
  have p':(0::G.sideDepths A s).Perm ((rearPoints T s A).map (T.cutTree.distance s)):=
    List.perm_append_comm.trans p
  have cp:J+1≤((rearPoints T s A).map (T.cutTree.distance s)).length:=by
    rw [←p'.length_eq];simp;omega
  have b:=bill_perm p' (J+1) cp
  rw [bill_zero_cons _ _ cap] at b
  unfold exactSeed DirectCodePrice seed TeachingPrice.shift price
  rw [direct_initial]
  simp [realDirect,immediate,locks,far,AFBridge.cut,TeachingPrice.tri,bill]
  -- bill on the empty A pool is zero; compare all exact row fields.
  have z:bill [] 0=0:=by simp [bill,weight]
  -- rewrite the one nontrivial sorted direct sum
  unfold bill at b
  simp [weight] at b ⊢
  rw [b]

theorem direct_old_offer (G:Scan.Adj T) {s J:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (ha:A s=true) (cap:J≤(G.sideDepths A s).length):
    ArithmeticOffer T s A ⟨0,J+1,0,false⟩ (DirectCodePrice T s A (J+1)):=by
  have p:=G.base_perm vs ns ha
  have l:=p.length_eq
  simp at l
  exact direct_offer _ (by omega)

theorem direct_zero_seed (G:Scan.Adj T) (s:Nat) (A:Holes):
    exactSeed ⟨0,0,0,false⟩ (DirectCodePrice T s A 0)=
      seed (realDirect G A s) 0 0 0:=by
  unfold exactSeed DirectCodePrice seed price
  rw [direct_initial]
  simp [realDirect,far,immediate,locks,AFBridge.cut,TeachingPrice.tri,bill,weight]

-- Whole real-tree theorem for the exact uncompressed teaching row
-- recurrences, retaining the original physical ArithmeticOffer model.
-- It is a checked bridge to the previous verified solver, not the new
-- four-quote enumeration theorem.
def RowBudget (T:RootedTree) (W:World) (B:Nat):Prop:=
  ∃ t p w,ArithmeticOffer T W.robot W.holes t p∧
      RowRun (exactSeed t p) (Scan.rows T W.robot W.holes) w∧w.c≤B

theorem rows_length_exact (T:RootedTree) (s:Nat) (A:Holes):
    (Scan.rows T s A).length=T.dep s:=by simp [Scan.rows]

theorem row_budget_iff {T:RootedTree} {W:World}
    (vs:T.valid W.robot) (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true) (B:Nat):
    SolvesWithin T W B↔W.robot=T.root∨W.robot≠T.root∧RowBudget T W B:=by
  rw [solves_af_iff vs va ha B]
  apply or_congr_right
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨t,p,f,off,⟨n,le,run⟩,budget⟩
    have d:=rows_length_exact T W.robot W.holes
    have h:(p:Int)+((Scan.rows T W.robot W.holes).length:Int)+n≤B:=by rw [d];omega
    obtain ⟨w,r,c⟩:=(exactSeed_budget t p _ B).mpr ⟨n,run,h⟩
    exact ⟨t,p,w,off,r,c⟩
  · rintro ⟨t,p,w,off,r,c⟩
    obtain ⟨n,run,le⟩:=(exactSeed_budget t p _ B).mp ⟨w,r,c⟩
    have nn:0≤n:=AFSaturation.run_cost_nonneg (greedy_sound run)
    have d:=rows_length_exact T W.robot W.holes
    rw [d] at le
    refine ⟨t,p,n.toNat,off,⟨n,by omega,run⟩,?_⟩
    omega

#print axioms real_direct_good
#print axioms bill_zero_cons
#print axioms direct_price_seed
#print axioms direct_old_offer
#print axioms direct_zero_seed
#print axioms row_budget_iff
end TeachingEntryBridge
