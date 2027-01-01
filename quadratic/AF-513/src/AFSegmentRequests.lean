import AFConcreteStages
import BatchRows
namespace P2775Temporal.AFBridge

-- A request stores precisely the C++ (i,u) plus the virtual flag used by
-- the batchRows invocation. Row data are accessed by immutable i.
structure SegAsk where
  i : Nat
  u : Int
  virt : Bool
deriving Repr, DecidableEq

structure SegRowMeta where
  H : Int
  G : Nat -- number of old side items, C++ sz(G)-1
  W : Nat -- number of six-window items, C++ sz(W)-1
deriving Repr, DecidableEq

def terminalTop (R : Nat) (maxB endHoles : Int) (meta : Nat→SegRowMeta) :=
  min endHoles (maxB-(meta R).H)

def terminalReqs (R : Nat) (maxB endHoles : Int) (meta : Nat→SegRowMeta) : List SegAsk :=
  (List.range' 1 (terminalTop R maxB endHoles meta).toNat).map fun (u:Nat)=>
    ⟨R,(u:Int),false⟩

def lowTest (minB maxB : Int) (meta : Nat→SegRowMeta) (i u : Nat) : Bool :=
  let t:=(meta i).H+u
  decide (t≤maxB ∧ minB<t+((meta i).G+1:Nat))

def lowReqs (R : Nat) (minB maxB : Int) (meta : Nat→SegRowMeta) (u : Nat) : List SegAsk :=
  ((List.range' 1 (R-1)).filter fun i=>lowTest minB maxB meta i u).map fun i=>
    ⟨i,u,false⟩

def firstV (i : Nat) (minB : Int) (meta : Nat→SegRowMeta) :=
  max 1 (minB-((meta i).H+32)-((meta i).G+1:Nat)+1)

def lastV (i : Nat) (maxB : Int) (meta : Nat→SegRowMeta) :=
  min ((meta i).W:Int) (maxB-((meta i).H+32))

def singleVirtualReqs (i : Nat) (minB maxB : Int) (meta : Nat→SegRowMeta) : List SegAsk :=
  (List.range' (firstV i minB meta).toNat
    (askCount (firstV i minB meta) (lastV i maxB meta))).map fun (v:Nat)=>⟨i,32+(v:Int),true⟩

def virtualReqs (R : Nat) (minB maxB : Int) (meta : Nat→SegRowMeta) (mod : Nat) : List SegAsk :=
  (modIndices R mod).flatMap fun i=>singleVirtualReqs i minB maxB meta

def segmentReqGroups (R : Nat) (minB maxB endHoles : Int) (meta : Nat→SegRowMeta) :=
  [terminalReqs R maxB endHoles meta]++
  (List.range' 1 32).map (lowReqs R minB maxB meta)++
  (List.range' 1 6).map (virtualReqs R minB maxB meta)

theorem req_group_count (R : Nat) (minB maxB endHoles : Int) (meta : Nat→SegRowMeta) :
    (segmentReqGroups R minB maxB endHoles meta).length=39 := by
  simp [segmentReqGroups]

theorem terminal_reqs_count (R n : Nat) (maxB endHoles : Int) (meta : Nat→SegRowMeta)
    (h:endHoles≤(n:Int)) : (terminalReqs R maxB endHoles meta).length≤n := by
  unfold terminalReqs terminalTop
  rw [List.length_map,List.length_range']
  have e:=Int.min_le_left endHoles (maxB-(meta R).H)
  have q:=Int.toNat_le_toNat (show min endHoles (maxB-(meta R).H)≤(n:Int) by omega)
  simpa using q

theorem low_reqs_count (R : Nat) (minB maxB : Int) (meta : Nat→SegRowMeta) :
    ((List.range' 1 32).map fun u=>(lowReqs R minB maxB meta u).length).sum≤32*(R-1) := by
  unfold lowReqs
  simp only [List.length_map]
  simpa [lowAsk] using low_ask_bound (List.range' 1 (R-1)) (fun i u=>lowTest minB maxB meta i u)

theorem strict_lists_same_members (xs ys : List Nat)
    (hx : xs.Pairwise (·<·)) (hy : ys.Pairwise (·<·)) (m:∀ x,x∈xs↔x∈ys) : xs=ys := by
  induction xs generalizing ys with
  | nil=>
    cases ys with
    | nil=>rfl
    | cons y ys=>have e: y∈([]:List Nat) := (m y).mpr (by simp); simp at e
  | cons x xs ih=>
    cases ys with
    | nil=>have e:x∈([]:List Nat):=(m x).mp (by simp); simp at e
    | cons y ys=>
      obtain ⟨headx,tailx⟩:=List.pairwise_cons.mp hx
      obtain ⟨heady,taily⟩:=List.pairwise_cons.mp hy
      have xm:x∈y::ys := (m x).mp (by simp)
      have ym:y∈x::xs := (m y).mpr (by simp)
      have eq:x=y := by
        rcases List.mem_cons.mp xm with e|e
        · exact e
        · rcases List.mem_cons.mp ym with e'|e'
          · exact e'.symm
          · have a:=heady x e
            have b:=headx y e'
            omega
      subst y
      have tail :∀ z,z∈xs↔z∈ys := by
        intro z
        constructor
        · intro zm
          have e: z∈x::ys := (m z).mp (by simp [zm])
          rcases List.mem_cons.mp e with rfl|m
          · have a:=headx _ zm; omega
          · exact m
        · intro zm
          have e:z∈x::xs := (m z).mpr (by simp [zm])
          rcases List.mem_cons.mp e with rfl|m
          · have a:=heady _ zm; omega
          · exact m
      rw [ih ys tailx taily tail]

theorem mod_indices_filter (R mod : Nat) (mp:1≤mod) (mh:mod≤6) :
    modIndices R mod=(List.range' 1 (R-1)).filter (fun i=>decide (i%6=mod%6)) := by
  apply strict_lists_same_members
  · unfold modIndices
    exact List.pairwise_lt_range' 6 (by decide)
  · exact List.Pairwise.filter _ (List.pairwise_lt_range' 1 (by decide))
  · intro i
    rw [mod_index_iff R mod i mp mh,List.mem_filter]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨lo,hi,eq⟩
      exact ⟨List.mem_range'.mpr ⟨i-1,by omega,by simp; omega⟩,eq⟩
    · rintro ⟨m,eq⟩
      obtain ⟨j,jh,e⟩:=List.mem_range'.mp m
      simp at e
      exact ⟨by omega,by omega,eq⟩

def virtualMeta (R : Nat) (minB maxB : Int) (meta : Nat→SegRowMeta) :=
  (List.range' 1 (R-1)).map fun i=>VirtualAsk.mk i (meta i).W (firstV i minB meta) (lastV i maxB meta)

theorem virtual_meta_good (R : Nat) (minB maxB : Int) (meta : Nat→SegRowMeta) :
    ∀ a∈virtualMeta R minB maxB meta,1≤a.first ∧ a.last≤(a.w:Int) := by
  intro a m
  obtain ⟨i,im,rfl⟩:=List.mem_map.mp m
  exact ⟨Int.le_max_left _ _,Int.min_le_left _ _⟩

theorem virtual_reqs_exact (R mod : Nat) (minB maxB : Int) (meta : Nat→SegRowMeta)
    (mp:1≤mod) (mh:mod≤6) :
    (virtualReqs R minB maxB meta mod).length=virtualBill (mod%6) (virtualMeta R minB maxB meta) := by
  unfold virtualReqs virtualBill virtualMeta
  rw [List.length_flatMap,mod_indices_filter R mod mp mh]
  have e (xs : List Nat) :
      ((xs.map fun i=>VirtualAsk.mk i (meta i).W (firstV i minB meta) (lastV i maxB meta)).filter
        (fun a=>decide (a.i%6=mod%6))) =
      (xs.filter fun i=>decide (i%6=mod%6)).map
        (fun i=>VirtualAsk.mk i (meta i).W (firstV i minB meta) (lastV i maxB meta)) := by
    induction xs with
    | nil=>rfl
    | cons i xs ih=>
      simp only [List.map_cons,List.filter_cons]
      dsimp only
      split <;> simp_all
  rw [e,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp [singleVirtualReqs,VirtualAsk.count,Function.comp_def]

theorem virtual_req_groups_count (R : Nat) (minB maxB : Int) (meta : Nat→SegRowMeta) :
    ((List.range' 1 6).map fun mod=>(virtualReqs R minB maxB meta mod).length).sum≤
      ((virtualMeta R minB maxB meta).map VirtualAsk.w).sum := by
  have h:=virtual_bills_bound (virtualMeta R minB maxB meta) (virtual_meta_good R minB maxB meta)
  have e : (List.range' 1 6).map (fun mod=>(virtualReqs R minB maxB meta mod).length)=
    (List.range' 1 6).map (fun mod=>virtualBill (mod%6) (virtualMeta R minB maxB meta)) := by
    apply List.map_congr_left
    intro mod m
    obtain ⟨j,jh,eq⟩:=List.mem_range'.mp m
    simp at eq
    exact virtual_reqs_exact R mod minB maxB meta (by omega) (by omega)
  rw [e]
  change virtualBill 1 (virtualMeta R minB maxB meta)+
    (virtualBill 2 (virtualMeta R minB maxB meta)+
    (virtualBill 3 (virtualMeta R minB maxB meta)+
    (virtualBill 4 (virtualMeta R minB maxB meta)+
    (virtualBill 5 (virtualMeta R minB maxB meta)+
    (virtualBill 0 (virtualMeta R minB maxB meta)+0))))) ≤_
  omega

theorem segment_req_total (n R : Nat) (minB maxB endHoles : Int) (meta : Nat→SegRowMeta)
    (h:endHoles≤(n:Int)) :
    ((segmentReqGroups R minB maxB endHoles meta).map List.length).sum≤
      n+32*(R-1)+((virtualMeta R minB maxB meta).map VirtualAsk.w).sum := by
  have a:=terminal_reqs_count R n maxB endHoles meta h
  have b:=low_reqs_count R minB maxB meta
  have c:=virtual_req_groups_count R minB maxB meta
  unfold segmentReqGroups
  simp only [List.map_append,Scan.Phys.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,List.map_map,Function.comp_def]
  omega

#print axioms req_group_count
#print axioms terminal_reqs_count
#print axioms low_reqs_count
#print axioms strict_lists_same_members
#print axioms mod_indices_filter
#print axioms virtual_meta_good
#print axioms virtual_reqs_exact
#print axioms virtual_req_groups_count
#print axioms segment_req_total

end P2775Temporal.AFBridge