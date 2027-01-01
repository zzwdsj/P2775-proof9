import AFEntryPrice
import AFSigned
namespace P2775Temporal.AFBridge

def minOpt (a b : Option Int) : Option Int :=
  match a,b with
  | none,b => b
  | a,none => a
  | some a,some b => some (min a b)

def AtMost (a : Option Int) (B : Int) := ∃ n, a=some n ∧ n≤B

theorem minOpt_le (a b : Option Int) (B : Int) :
    AtMost (minOpt a b) B ↔ AtMost a B ∨ AtMost b B := by
  cases a <;> cases b <;> simp [minOpt,AtMost,Int.min_def] <;>
    repeat' first | omega | split

def suffixMin (xs : List (Option Int)) : Option Int := xs.foldr minOpt none

theorem suffixMin_le (xs : List (Option Int)) (B : Int) :
    AtMost (suffixMin xs) B ↔ ∃ x∈xs, AtMost x B := by
  induction xs with
  | nil => simp [suffixMin,AtMost]
  | cons a as ih =>
    simp only [suffixMin,List.foldr_cons] at *
    rw [minOpt_le,ih]
    simp

def suffixScan : List (Option Int) → List (Option Int)
  | [] => []
  | a::as =>
    let qs := suffixScan as
    (minOpt a (qs.head?.getD none))::qs

theorem scan_head (xs : List (Option Int)) :
    (suffixScan xs).head?.getD none=suffixMin xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp [suffixScan,suffixMin] at *
    rw [ih]

theorem scan_length (xs : List (Option Int)) :
    (suffixScan xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [suffixScan,ih]

theorem scan_index (xs : List (Option Int)) (i : Nat) :
    (suffixScan xs)[i]?.getD none=suffixMin (xs.drop i) := by
  induction xs generalizing i with
  | nil => simp [suffixScan,suffixMin]
  | cons a as ih =>
    cases i with
    | zero => 
      simpa using scan_head (a::as)
    | succ i => simpa [suffixScan] using ih i

theorem suffix_scan_bound (xs : List (Option Int)) (i : Nat) (B : Int) :
    AtMost ((suffixScan xs)[i]?.getD none) B ↔
      ∃ x∈xs.drop i, AtMost x B := by
  rw [scan_index,suffixMin_le]
  
def shortCell (xs : List (Option Int)) (i : Nat) : Option Int :=
  ((suffixScan xs)[i]?.getD none).map (fun c=>c+(i*(i+1)/2:Nat))

theorem short_cell_iff (xs : List (Option Int)) (i : Nat) (B : Int) :
    AtMost (shortCell xs i) B ↔
      ∃ x∈xs.drop i, ∃ c, x=some c ∧ c+(i*(i+1)/2:Nat)≤B := by
  let d := (i*(i+1)/2:Nat)
  have e : AtMost (shortCell xs i) B ↔ AtMost ((suffixScan xs)[i]?.getD none) (B-(d:Int)) := by
    unfold shortCell
    change AtMost (Option.map (fun c : Int=>c+(d:Int)) _) B ↔ _
    cases h : ((suffixScan xs)[i]?.getD none) <;> simp [AtMost] <;> omega
  rw [e,suffix_scan_bound]
  simp only [AtMost]
  constructor
  · rintro ⟨x,m,c,eq,le⟩
    exact ⟨x,m,c,eq,by dsimp [d] at le; omega⟩
  · rintro ⟨x,m,c,eq,le⟩
    exact ⟨x,m,c,eq,by dsimp [d]; omega⟩
  
#print axioms minOpt_le
#print axioms suffixMin_le
#print axioms scan_head
#print axioms scan_index
#print axioms short_cell_iff
-- Signed differences in preparation parameter; increasing row index increases each difference.
def Delta (f : Nat→Int) (m : Nat) := f (m+1)-f m

def ConvexOn (f : Nat→Int) (lo hi : Nat) :=
  ∀ a b, lo≤a → a≤b → b<hi → Delta f a≤Delta f b

def IsLeftMin (f : Nat→Int) (lo hi m : Nat) : Prop :=
  lo≤m ∧ m≤hi ∧ (∀ k, lo≤k→k≤hi→f m≤f k) ∧
    (∀ k, lo≤k→k<m→f m<f k)

def moveLeft (f : Nat→Int) (lo : Nat) : Nat→Nat→Nat
  | 0,m => m
  | n+1,m => if m>lo ∧ f (m-1)≤f m then moveLeft f lo n (m-1) else m

theorem left_step_strict (f : Nat→Int) {lo hi : Nat}
    (h : ∀ j, lo≤j→j<hi→Delta f j<0) :
    ∀ a b, lo≤a→a<b→b≤hi→f b<f a := by
  intro a b al ab bh
  induction b with
  | zero => omega
  | succ b ih =>
    have e := h b (by omega) (by omega)
    unfold Delta at e
    by_cases same : a=b
    · subst a
      omega
    · have q := ih (by omega) (by omega)
      omega

theorem right_step_weak (f : Nat→Int) {lo hi : Nat}
    (h : ∀ j, lo≤j→j<hi→0≤Delta f j) :
    ∀ a b, lo≤a→a≤b→b≤hi→f a≤f b := by
  intro a b al ab bh
  induction b with
  | zero =>
    have e : a=0 := by omega
    rw [e]
    omega
  | succ b ih =>
    by_cases same : a=b+1
    · rw [same]
      omega
    · have e := h b (by omega) (by omega)
      unfold Delta at e
      have q := ih (by omega) (by omega)
      omega

theorem moveLeft_stop {f : Nat→Int} {lo m fuel : Nat} (lm : lo≤m) (hf : m-lo≤fuel) :
    let j := moveLeft f lo fuel m
    lo≤j ∧ j≤m ∧ (j=lo ∨ f j<f (j-1)) ∧
    (∀ k, j≤k→k<m→0≤Delta f k) := by
  induction fuel generalizing m with
  | zero =>
    have e : m=lo := by omega
    subst m
    simp [moveLeft]
    intro k h1 h2
    omega
  | succ n ih =>
    simp only [moveLeft]
    split
    · rename_i h
      have lm' : lo≤m-1 := by omega
      have hf' : m-1-lo≤n := by omega
      obtain ⟨a,b,c,d⟩ := ih lm' hf'
      refine ⟨a,by omega,c,?_⟩
      intro k lo' hi'
      by_cases e : k=m-1
      · subst k
        unfold Delta
        have q := h.2
        rw [show m-1+1=m by omega]
        omega
      · exact d k lo' (by omega)
    · rename_i h
      refine ⟨lm,by omega,?_,?_⟩
      · omega
      · intros
        omega

theorem moveLeft_min {f : Nat→Int} {lo m hi : Nat} (lm : lo≤m) (mh : m≤hi)
    (cv : ConvexOn f lo hi) (right : ∀ k,m≤k→k<hi→0≤Delta f k) :
    IsLeftMin f lo hi (moveLeft f lo (m-lo) m) := by
  obtain ⟨a,b,st,r⟩ := moveLeft_stop (f:=f) lm (show m-lo≤m-lo by omega)
  let j := moveLeft f lo (m-lo) m
  change lo≤j at a
  change j≤m at b
  change j=lo ∨ f j<f (j-1) at st
  change (∀ k,j≤k→k<m→0≤Delta f k) at r
  have rr : ∀ k,j≤k→k<hi→0≤Delta f k := by
    intro k jk kh
    by_cases le : k<m
    · exact r k jk le
    · exact right k (by omega) kh
  have ll : ∀ k,lo≤k→k<j→Delta f k<0 := by
    intro k lk kj
    rcases st with e|e
    · omega
    · have z := cv k (j-1) lk (by omega) (by omega)
      unfold Delta at z ⊢
      rw [show j-1+1=j by omega] at z
      omega
  change IsLeftMin f lo hi j
  refine ⟨a,by omega,?_,?_⟩
  · intro k kl kh
    by_cases le : k<j
    · have q := left_step_strict f ll k j kl le (by omega)
      omega
    · exact right_step_weak f rr j k (by omega) (by omega) kh
  · intro k kl kj
    exact left_step_strict f ll k j kl kj (by omega)

theorem next_row_min {f g : Nat→Int} {lo hi hi' m : Nat}
    (old : IsLeftMin f lo hi m) (news : lo≤hi') (bounds : hi'≤hi)
    (oldcv : ConvexOn f lo hi) (cv : ConvexOn g lo hi') (mon : ∀ k,lo≤k→k<hi'→Delta f k≤Delta g k) :
    IsLeftMin g lo hi' (moveLeft g lo ((min m hi')-lo) (min m hi')) := by
  apply moveLeft_min
  · have := old.1
    omega
  · omega
  · exact cv
  · intro k mk kh
    have ml := old.1
    have l : m≤k := by omega
    have q := old.2.2.1 (m+1) (by omega) (by omega)
    have d := oldcv m k old.1 l (by omega)
    have dd := mon k (by omega) kh
    simp only [Delta] at d dd ⊢
    omega

#print axioms moveLeft_stop
#print axioms moveLeft_min
#print axioms next_row_min
def scanRows (f : Nat→Nat→Int) (upper : Nat→Nat) (lo : Nat) : Nat→Nat
  | 0 => moveLeft (f 0) lo (upper 0-lo) (upper 0)
  | i+1 => let m:=min (scanRows f upper lo i) (upper (i+1))
           moveLeft (f (i+1)) lo (m-lo) m

theorem scanRows_min (f : Nat→Nat→Int) (upper : Nat→Nat) (lo : Nat)
    (dom : ∀ i, lo≤upper i)
    (mono : ∀ i, upper (i+1)≤upper i)
    (cv : ∀ i, ConvexOn (f i) lo (upper i))
    (inc : ∀ i k,lo≤k→k<upper (i+1)→Delta (f i) k≤Delta (f (i+1)) k) :
    ∀ i, IsLeftMin (f i) lo (upper i) (scanRows f upper lo i) := by
  intro i
  induction i with
  | zero =>
    exact moveLeft_min (dom 0) (by omega) (cv 0) (by intros; omega)
  | succ i ih =>
    exact next_row_min ih (dom (i+1)) (mono i) (cv i) (cv (i+1)) (inc i)

theorem scanRows_decrease (f : Nat→Nat→Int) (upper : Nat→Nat) (lo : Nat)
    (dom : ∀ i, lo≤upper i)
    (mono : ∀ i, upper (i+1)≤upper i)
    (cv : ∀ i, ConvexOn (f i) lo (upper i))
    (inc : ∀ i k,lo≤k→k<upper (i+1)→Delta (f i) k≤Delta (f (i+1)) k) :
    ∀ i, scanRows f upper lo (i+1)≤scanRows f upper lo i := by
  intro i
  have m := scanRows_min f upper lo dom mono cv inc i
  have lm : lo≤min (scanRows f upper lo i) (upper (i+1)) := by
    have := m.1
    have := dom (i+1)
    omega
  have e := moveLeft_stop (f:=f (i+1)) lm (show _≤_ by omega) (fuel:=min (scanRows f upper lo i) (upper (i+1))-lo)
  have q := e.2.1
  change moveLeft (f (i+1)) lo (min (scanRows f upper lo i) (upper (i+1))-lo) (min (scanRows f upper lo i) (upper (i+1)))≤_ at q
  simp only [scanRows]
  omega

def scanCost (f : Nat→Nat→Int) (upper : Nat→Nat) (lo : Nat) : Nat→Nat
  | 0 => 1+upper 0-scanRows f upper lo 0
  | i+1 => scanCost f upper lo i+1+
            (scanRows f upper lo i-scanRows f upper lo (i+1))

theorem scanRows_cost (f : Nat→Nat→Int) (upper : Nat→Nat) (lo : Nat)
    (dom : ∀ i, lo≤upper i)
    (mono : ∀ i, upper (i+1)≤upper i)
    (cv : ∀ i, ConvexOn (f i) lo (upper i))
    (inc : ∀ i k,lo≤k→k<upper (i+1)→Delta (f i) k≤Delta (f (i+1)) k) :
    ∀ i, scanCost f upper lo i+scanRows f upper lo i=i+1+upper 0 := by
  intro i
  induction i with
  | zero =>
    have e := (scanRows_min f upper lo dom mono cv inc 0).2.1
    simp only [scanCost]
    omega
  | succ i ih =>
    have d := scanRows_decrease f upper lo dom mono cv inc i
    simp only [scanCost]
    omega

#print axioms scanRows_min
#print axioms scanRows_decrease
#print axioms scanRows_cost
theorem scanRows_min_bounded (f : Nat→Nat→Int) (upper : Nat→Nat) (lo N : Nat)
    (dom : ∀ i≤N, lo≤upper i)
    (mono : ∀ i<N, upper (i+1)≤upper i)
    (cv : ∀ i≤N, ConvexOn (f i) lo (upper i))
    (inc : ∀ i<N, ∀ k,lo≤k→k<upper (i+1)→Delta (f i) k≤Delta (f (i+1)) k) :
    ∀ i≤N, IsLeftMin (f i) lo (upper i) (scanRows f upper lo i) := by
  intro i
  induction i with
  | zero =>
    intro le
    exact moveLeft_min (dom 0 le) (by omega) (cv 0 le) (by intros; omega)
  | succ i ih =>
    intro le
    have lt : i<N := by omega
    exact next_row_min (ih (by omega)) (dom (i+1) le) (mono i lt)
      (cv i (by omega)) (cv (i+1) le) (inc i lt)

theorem scanRows_cost_bounded (f : Nat→Nat→Int) (upper : Nat→Nat) (lo N : Nat)
    (dom : ∀ i≤N, lo≤upper i)
    (mono : ∀ i<N, upper (i+1)≤upper i)
    (cv : ∀ i≤N, ConvexOn (f i) lo (upper i))
    (inc : ∀ i<N, ∀ k,lo≤k→k<upper (i+1)→Delta (f i) k≤Delta (f (i+1)) k) :
    ∀ i≤N, scanCost f upper lo i+scanRows f upper lo i=i+1+upper 0 := by
  intro i
  induction i with
  | zero =>
    intro le
    have e := (scanRows_min_bounded f upper lo N dom mono cv inc 0 le).2.1
    simp only [scanCost]
    omega
  | succ i ih =>
    intro le
    have m := scanRows_min_bounded f upper lo N dom mono cv inc i (by omega)
    have lm : lo≤min (scanRows f upper lo i) (upper (i+1)) := by
      have := m.1
      have := dom (i+1) le
      omega
    have e := moveLeft_stop (f:=f (i+1)) lm (show _≤_ by omega) (fuel:=min (scanRows f upper lo i) (upper (i+1))-lo)
    have q := e.2.1
    have d : scanRows f upper lo (i+1)≤scanRows f upper lo i := by
      simp only [scanRows]
      omega
    have h := ih (by omega)
    simp only [scanCost]
    omega

#print axioms scanRows_min_bounded
#print axioms scanRows_cost_bounded
def entryUpper (H fixed endp i : Nat) := min endp (H+fixed-i)
def entryRows (peer arm : List Int) (fixed : List Nat) (d H start v : Nat) :=
  fun i m => entryCurve peer arm fixed d H start v i m

theorem conv_of_adj {f : Nat→Int} {lo hi : Nat}
    (adj : ∀ j,lo≤j→j+1<hi→Delta f j≤Delta f (j+1)) :
    ConvexOn f lo hi := by
  intro a b al ab bh
  induction b with
  | zero => have e : a=0 := by omega
            rw [e]
            omega
  | succ b ih =>
    by_cases h : a=b+1
    · rw [h]
      omega
    · have e := adj b (by omega) (by omega)
      have q := ih (by omega) (by omega)
      omega

theorem curve_valid_box (peer arm : List Int) (fixed : List Nat) (d H start v lo endp : Nat)
    (po : peer.Pairwise (fun a b=>a≤b)) (ao : arm.Pairwise (fun a b=>a≤b))
    (l : 1≤lo) (lv : v≤lo) (lp : H-lo≤peer.length) (lh : lo≤endp)
    (eh : endp≤H) (ea : endp≤arm.length+1) :
    let N := H+fixed.length-lo
    let upper := entryUpper H fixed.length endp
    let f := entryRows peer arm fixed d H start v
    (∀ i≤N, lo≤upper i) ∧
    (∀ i<N, upper (i+1)≤upper i) ∧
    (∀ i≤N, ConvexOn (f i) lo (upper i)) ∧
    (∀ i<N, ∀ k,lo≤k→k<upper (i+1)→Delta (f i) k≤Delta (f (i+1)) k) := by
  dsimp only [entryUpper,entryRows]
  refine ⟨?_,?_,?_,?_⟩
  · intro i il
    omega
  · intro i il
    omega
  · intro i il
    apply conv_of_adj
    intro j lj jh
    unfold Delta
    exact curve_convex_adj peer arm fixed d H start v i j po ao
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro i ii j lj jh
    unfold Delta
    exact curve_rank_adj peer arm fixed d H start v i j
      (by omega) (by omega) (by omega) (by omega)

theorem curve_scan_exact (peer arm : List Int) (fixed : List Nat) (d H start v lo endp : Nat)
    (po : peer.Pairwise (fun a b=>a≤b)) (ao : arm.Pairwise (fun a b=>a≤b))
    (l : 1≤lo) (lv : v≤lo) (lp : H-lo≤peer.length) (lh : lo≤endp)
    (eh : endp≤H) (ea : endp≤arm.length+1) :
    let N := H+fixed.length-lo
    let upper := entryUpper H fixed.length endp
    let f := entryRows peer arm fixed d H start v
    ∀ i≤N,
      IsLeftMin (f i) lo (upper i) (scanRows f upper lo i) ∧
      scanCost f upper lo i+scanRows f upper lo i=i+1+upper 0 := by
  dsimp only
  obtain ⟨dom,mono,cv,inc⟩ := curve_valid_box peer arm fixed d H start v lo endp po ao l lv lp lh eh ea
  intro i le
  exact ⟨scanRows_min_bounded _ _ _ _ dom mono cv inc i le,
    scanRows_cost_bounded _ _ _ _ dom mono cv inc i le⟩
#print axioms curve_valid_box
#print axioms curve_scan_exact
theorem curve_scan_price_le (peer arm : List Int) (fixed : List Nat) (d H start v lo endp walk : Nat)
    (po : peer.Pairwise (fun a b=>a≤b)) (ao : arm.Pairwise (fun a b=>a≤b))
    (l : 1≤lo) (lv : v≤lo) (lp : H-lo≤peer.length) (lh : lo≤endp)
    (eh : endp≤H) (ea : endp≤arm.length+1) (vp : 0<v)
    (i m : Nat) (il : i≤H+fixed.length-lo) (ml : lo≤m)
    (mh : m≤entryUpper H fixed.length endp i) :
    let best := scanRows (entryRows peer arm fixed d H start v) (entryUpper H fixed.length endp) lo i
    let price := fun x => codeBase (preparedBins peer arm fixed H x) (d+1)
      ((signedTake peer (H-x)).1+(signedTake arm (x-1)).1+((x:Int)-start).natAbs+walk)
      Pay.NONE Pay.NONE i+
      codeLockFee (preparedBins peer arm fixed H x) (d+1) Pay.NONE Pay.NONE (d+1+v)
    price best≤price m := by
  obtain ⟨minimum,cost⟩ :=
    curve_scan_exact peer arm fixed d H start v lo endp po ao l lv lp lh eh ea i il
  let b := scanRows (entryRows peer arm fixed d H start v) (entryUpper H fixed.length endp) lo i
  change IsLeftMin (entryRows peer arm fixed d H start v i) lo (entryUpper H fixed.length endp i) b at minimum
  have bl := minimum.1
  have bh := minimum.2.1
  have ord := minimum.2.2.1 m ml mh
  unfold entryRows at ord
  unfold entryUpper at mh bh
  dsimp only
  change codeBase (preparedBins peer arm fixed H b) _ _ _ _ _+
      codeLockFee (preparedBins peer arm fixed H b) _ _ _ _≤_
  rw [curve_matches_long peer arm fixed d H start v i b walk
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) vp,
    curve_matches_long peer arm fixed d H start v i m walk
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) vp]
  omega

#print axioms curve_scan_price_le
end P2775Temporal.AFBridge
