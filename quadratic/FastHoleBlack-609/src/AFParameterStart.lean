import AFParameterGeometry
namespace AFParameterStart
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T:RootedTree}

def entries (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) :=
  readLabels (wholeFastE G s A) (entryN T s A)
    (min C ((rows T s A).map targets).sum) (min C ((rows T s A).map holes).sum)

theorem entries_exact (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (a l b:Nat) (c:Int) :
    Label.mk ⟨a,l,b⟩ c∈entries G s A C↔
    Label.mk ⟨a,l,b⟩ c∈wholeFastLabels G s A ∧ a+l≤C ∧ b≤C := by
  unfold entries wholeFastLabels
  rw [read_label_exact,read_label_exact]
  simp only [Nat.le_min]
  constructor
  · rintro ⟨x,⟨y,z⟩,u,⟨v,w⟩,q⟩; exact ⟨⟨x,z,u,w,q⟩,y,v⟩
  · rintro ⟨⟨x,z,u,w,q⟩,y,v⟩; exact ⟨x,⟨y,z⟩,u,⟨v,w⟩,q⟩

theorem entries_nat (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (v:AFBridge.Label)
    (vm:v∈entries G s A C) : ∃ a l b:Nat,v=⟨⟨a,l,b⟩,v.c⟩ := by
  unfold entries readLabels at vm
  obtain ⟨l,lm,h⟩:=List.mem_flatMap.mp vm
  obtain ⟨a,am,h⟩:=List.mem_flatMap.mp h
  obtain ⟨b,bm,h⟩:=List.mem_filterMap.mp h
  cases j:getE (wholeFastE G s A) ⟨l,a,b⟩ with
  | none=>simp [j] at h
  | some z=>simp [j] at h;rw [←h];exact ⟨a,l,b,rfl⟩

theorem entries_sub (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (v:AFBridge.Label)
    (vm:v∈entries G s A C) : v∈wholeFastLabels G s A ∧ Valid v.v ∧ key v.v≤(C:Int) ∧ v.v.b≤(C:Int) := by
  obtain ⟨a,l,b,e⟩:=entries_nat G s A C v vm
  have q:Label.mk ⟨a,l,b⟩ v.c∈entries G s A C := by rwa [←e]
  have z:=(entries_exact G s A C a l b v.c).mp q
  rw [e]
  refine ⟨z.1,?_,?_,?_⟩
  · simp [Valid]
  · simp [key];omega
  · change (b:Int)≤(C:Int); omega

theorem entries_size (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) :
    (entries G s A C).length≤3*(C+1)*(C+1) := by
  exact Nat.le_trans (read_labels_size _ _ _ _) (Nat.mul_le_mul
    (Nat.mul_le_mul_left 3 (by omega : min C ((rows T s A).map targets).sum+1≤C+1))
    (by omega))

def init (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout) :=
  initialAfter (entries G s A C) L.leading.length (L.leading.countP Layer.realHole)
    (min C (sourceLeadHoles L)) (min C (sourceLeadTasks L)) (trueLeadFee L) trueLeadTriangle
    (exactOrdinaryRule trueLeadTriangle)

def leadingRows (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout) : Nat :=
  if L.leading.length=0 then 0 else
    denseSum (actualBatchGroups .release (min C (sourceLeadHoles L)) (min C (sourceLeadTasks L)) L.leading.length
      (releaseCurves (entries G s A C) L.leading.length (L.leading.countP Layer.realHole)
        (min C (sourceLeadHoles L)) (min C (sourceLeadTasks L)) (trueLeadFee L)))

theorem init_bounds (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout) :
    trimCap C (init G s A C L) ∧ (init G s A C L).length≤60*(C+1)*(C+1) ∧
    leadingRows G s A C L≤9*(C+1)*(C+1) := by
  let fs:=entries G s A C
  let r:=L.leading.length
  let H:=L.leading.countP Layer.realHole
  let h:=min C (sourceLeadHoles L)
  let t:=min C (sourceLeadTasks L)
  let fee:=trueLeadFee L
  let pref:=trueLeadTriangle
  let sel:=exactOrdinaryRule pref
  have cap:trimCap C fs:=fun v vm=>(entries_sub G s A C v vm).2
  have len:=entries_size G s A C
  have ic:inputCap C C fs:=⟨fun v m=>(cap v m).1,fun v m=>(cap v m).2,fun v m=>Or.inl (cap v m).2.1⟩
  have hr:H≤r:=List.countP_le_length
  have hn:h≤C:=Nat.min_le_left _ _
  have tn:t≤C:=Nat.min_le_left _ _
  by_cases z:r=0
  · unfold init initialAfter leadingRows
    change trimCap C (if r=0 then fs else _) ∧ (if r=0 then fs else _).length≤_ ∧ (if r=0 then 0 else _)≤_
    simp only [if_pos z]
    change fs.length≤3*(C+1)*(C+1) at len
    rw [Nat.mul_assoc] at len ⊢
    exact ⟨cap,by omega,by omega⟩
  · have out:=corridor_after_valid fs r H h t C C fee pref sel ic hr tn hn
    have e:=release_curves_facts fs r H h t C C fee ic hr hn tn
    have cc:curveCap C (releaseCurves fs r H h t fee):=fun x m=>⟨(e x m).1,(e x m).2.1⟩
    have g:=actual_group_spec C _ cc .release h t r
    have rows:=initial_group_rows C _ g (fun g m=>by
      obtain ⟨rr,rm,rfl⟩:=List.mem_map.mp m
      simp [makeBatchGroup]
      omega)
    have sz:=corridor_after_size fs r H h t fee pref sel (exact_ordinary_bound pref) (fun v m=>(cap v m).1)
    unfold init initialAfter leadingRows
    change trimCap C (if r=0 then fs else corridorAfter fs r H h t fee pref sel) ∧
      (if r=0 then fs else corridorAfter fs r H h t fee pref sel).length≤_ ∧
      (if r=0 then 0 else denseSum (actualBatchGroups .release h t r (releaseCurves fs r H h t fee)))≤_
    simp only [if_neg z]
    refine ⟨out.2,?_,rows⟩
    change fs.length≤3*(C+1)*(C+1) at len
    rw [Nat.mul_assoc] at len rows ⊢
    omega

#print axioms entries_exact
#print axioms entries_sub
#print axioms entries_size
#print axioms init_bounds
end AFParameterStart

