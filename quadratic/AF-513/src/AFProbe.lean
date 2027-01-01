import ScanBudget
import FirstGive
namespace AFNorm
def delta (p c n x : Int) : Int := min p (max 0 (n-x-c))
def oldBal (p q c n x : Int) : Int := p-q+c-n+x
def newBal (p q c n x : Int) : Int := c-q-n+x+delta p c n x

theorem fold_debt (p q c n x : Int) (hp : 0 ≤ p) (_hq : 0 ≤ q)
    (hPQ : p = 0 ∨ q = 0) :
    max 0 (-(oldBal p q c n x)) = max 0 (-(newBal p q c n x)) ∧
    p - delta p c n x + max 0 (newBal p q c n x) = max 0 (oldBal p q c n x) := by
  unfold oldBal newBal delta
  simp only [Int.min_def, Int.max_def]
  rcases hPQ with h | h <;>
    repeat' first | omega | split

theorem fold_legal (a p c n x : Int) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hxa : x ≤ a) (hxn : x ≤ n) :
    0 ≤ delta p c n x ∧ x + delta p c n x ≤ a+p ∧ x+delta p c n x ≤ n := by
  unfold delta
  simp only [Int.min_def, Int.max_def]
  repeat' first | omega | split

theorem fold_discount (p c x : Int) (hp : 0 ≤ p) (hc : 1 ≤ c)
    (hx : x ≤ 2) :
    (x < 2 ↔ x + delta p c 2 x < 2) := by
  unfold delta
  simp only [Int.min_def, Int.max_def]
  repeat' first | omega | split

theorem reverse_dom (a p q c n x : Int) (hp : 0 ≤ p) (ha : 0 ≤ a)
    (hx : 0 ≤ x) (hxp : x ≤ a+p) (hxn : x ≤ n) :
    let xOld := min a x
    let bOld := p-q+c-n+xOld
    let bNew := c-q-n+x
    let aOld := a-xOld+max 0 bOld
    let aNew := a+p-x+max 0 bNew
    0 ≤ xOld ∧ xOld ≤ a ∧ xOld ≤ n ∧ xOld ≤ x ∧
      max 0 (-bOld) ≤ max 0 (-bNew) ∧ aOld ≤ aNew ∧
      aOld-max 0 (-bOld) = aNew-max 0 (-bNew) := by
  dsimp only
  simp only [Int.min_def, Int.max_def]
  repeat' first | omega | split

theorem cut_normal (b : Int) :
    max 0 b + max 0 (-b) = if 0 ≤ b then b else -b := by
  simp only [Int.max_def]
  repeat' first | omega | split

#print axioms fold_debt
#print axioms fold_legal
#print axioms fold_discount
#print axioms reverse_dom
#print axioms cut_normal
end AFNorm

namespace P2775Temporal
namespace AFBridge
open Scan

structure State where
  a : Int
  l : Int
  b : Int
  deriving DecidableEq

def norm (t : EntryState) : State :=
  ⟨(t.a : Int) + max 0 t.b, t.l, max 0 (-t.b)⟩

def cut (t : State) : Int := t.a + t.l + t.b

def balance (r : Layer) (t : State) (p : Pick) (x : Int) : Int :=
  (r.realHole.toNat : Int) + p.m - 1 - p.stop + x - t.b

def out (r : Layer) (t : State) (p : Pick) (x : Int) : State :=
  ⟨t.a-x+(if p.stop=1 then t.l else 0)+max 0 (balance r t p x),
   (p.y : Int)+(if p.stop=1 then 0 else t.l),
   max 0 (-(balance r t p x))⟩

def extra (r : Layer) (t : EntryState) (p : Pick) : Int :=
  AFNorm.delta (max 0 t.b) ((r.realHole.toNat : Int)+p.m) (1+(p.stop : Int)) p.x

theorem balance_split (b : Int) :
    b = max 0 b - max 0 (-b) ∧ (max 0 b=0 ∨ max 0 (-b)=0) ∧
    0 ≤ max 0 b ∧ 0 ≤ max 0 (-b) := by
  simp only [Int.max_def]
  repeat' first | omega | split

theorem norm_cut (t : EntryState) : cut (norm t) = (Scan.cut t : Int) := by
  unfold cut norm Scan.cut
  simp only [Int.natCast_add]
  have q := AFNorm.cut_normal t.b
  by_cases h : 0 ≤ t.b
  · have e : (t.b.natAbs : Int)=t.b := by omega
    simp [h] at q
    omega
  · have e : (t.b.natAbs : Int)= -t.b := by omega
    simp [h] at q
    omega

theorem no_give {r : Layer} {t : EntryState} {p : Pick} (g : Legal r t p)
    (h : t.need = false) : p.give = 0 := by
  have d := g.debit
  simp [h] at d
  exact d

theorem own_real {r : Layer} {t : EntryState} {p : Pick} (g : Legal r t p)
    (h : t.need=false) : Scan.own r t p = r.realHole.toNat := by
  have k := no_give g h
  cases hr : r.realHole <;> simp [Scan.own, Scan.dc, h, k, hr]

theorem norm_out {r : Layer} {t : EntryState} {p : Pick} (g : Legal r t p)
    (hn : t.need=false) :
    norm (Scan.out r t p) = out r (norm t) p ((p.x : Int)+extra r t p) := by
  obtain ⟨eq,pq,hp,hq⟩ := balance_split t.b
  have b := own_real g hn
  have hx := g.available
  have hh := AFNorm.fold_debt (max 0 t.b) (max 0 (-t.b))
    ((r.realHole.toNat : Int)+p.m) (1+(p.stop : Int)) p.x hp hq pq
  unfold AFNorm.oldBal AFNorm.newBal at hh
  unfold extra norm out balance Scan.out
  simp only [b, Int.natCast_add, Int.ofNat_sub hx]
  congr 1 <;> (try split) <;> omega


def Valid (t : State) := 0 ≤ t.a ∧ 0 ≤ t.l ∧ 0 ≤ t.b

def Finished (t : State) := t.a=0 ∧ t.l=0 ∧ t.b=0

structure LegalAF (r : Layer) (t : State) (p : Pick) (x : Int) : Prop where
  valid : Valid t
  give : p.give=0
  capacity : p.m≤r.side.length
  parking : p.stop≤r.canStop
  bit : p.stop≤1
  last : r.terminal=true → p.stop=0 ∧ p.y=0
  nonneg : 0≤x
  available : x≤t.a
  use : x≤1+(p.stop : Int)
  release : p.y≤1+p.stop

def fee (r : Layer) (p : Pick) (x : Int) : Nat :=
  (r.side.take p.m).sum + 3*p.stop + (if p.y=2 then 1 else 0) -
    (if p.stop=1 ∧ p.m>0 ∧ x<1+(p.stop : Int) then 2 else 0)

theorem norm_valid (t : EntryState) : Valid (norm t) := by
  obtain ⟨_,_,hp,hq⟩ := balance_split t.b
  simp only [Valid,norm]
  omega

theorem norm_legal {r : Layer} {t : EntryState} {p : Pick} (g : Scan.Legal r t p)
    (hn : t.need=false) : LegalAF r (norm t) p ((p.x : Int)+extra r t p) := by
  have hg := no_give g hn
  have hp := (balance_split t.b).2.2.1
  have hx := g.available
  have hu := g.use
  have hc : 0 ≤ (r.realHole.toNat : Int)+p.m := by omega
  have ha : (p.x : Int) ≤ (t.a : Int) := by omega
  have hm : (p.x : Int) ≤ 1+(p.stop : Int) := by omega
  have h := AFNorm.fold_legal (t.a : Int) (max 0 t.b) ((r.realHole.toNat : Int)+p.m)
    (1+(p.stop : Int)) p.x hp hc ha hm
  have cap : p.m≤r.side.length := by
    have q := g.capacity
    omega
  refine ⟨norm_valid t,hg,cap,g.parking,g.bit,g.last,?_,?_,?_,g.release⟩
  all_goals simp only [extra,norm] <;> omega

theorem norm_fee {r : Layer} {t : EntryState} {p : Pick} (g : Scan.Legal r t p)
    (hn : t.need=false) : fee r p ((p.x : Int)+extra r t p)=localFee r p := by
  have hg := no_give g hn
  have hs : Scan.ds r p=0 := by simp [Scan.ds,hg]
  by_cases hd : p.stop=1 ∧ p.m>0
  · obtain ⟨hz,hmp⟩ := hd
    have hp := (balance_split t.b).2.2.1
    have hc : 1≤(r.realHole.toNat : Int)+p.m := by omega
    have hx := g.use
    have hhx : (p.x : Int)≤2 := by omega
    have h := AFNorm.fold_discount (max 0 t.b) ((r.realHole.toNat : Int)+p.m) p.x hp hc hhx
    have e : ((p.x : Int)+extra r t p < 2) ↔ ((p.x : Int)<2) := by
      simpa [extra,hz] using h.symm
    have e2 : ((p.x : Int)+extra r t p < 2) ↔ p.x<2 := by omega
    unfold fee localFee
    simp [hs,hg,hz,hmp,e2]
  · by_cases hz : p.stop=1
    · have hm : ¬ 0<p.m := by simp [hz] at hd; omega
      simp [fee,localFee,hs,hg,hz,hm]
    · simp [fee,localFee,hs,hg,hz]

inductive Run : State → List Layer → Int → Prop where
  | nil {t} : Finished t → Run t [] 0
  | cons {t r p x rs n} : LegalAF r t p x → Run (out r t p x) rs n →
      Run t (r::rs) ((fee r p x : Int)+cut (out r t p x)+n)

theorem run_forward {t : EntryState} {rs : List Layer} {n : Nat}
    (g : Scan.Run t rs n) (hn : t.need=false) :
    Run (norm t) rs n := by
  induction g with
  | nil h =>
    obtain ⟨a,l,b,_⟩ := h
    exact .nil (by simp [Finished,norm,a,l,b])
  | @cons t r p rs n legal old ih =>
    have nh : (Scan.out r t p).need=false := by simp [Scan.out,hn]
    have tail := ih nh
    have e := norm_out legal hn
    rw [e] at tail
    have f := norm_fee legal hn
    have c := norm_cut (Scan.out r t p)
    rw [e] at c
    exact (by simpa only [Int.natCast_add, f,c] using (Run.cons (norm_legal legal hn) tail))


def net (t : State) := t.a+t.l-t.b

def Dom (u v : State) := u.b≤v.b ∧ u.l≤v.l ∧ net u=net v

def backPick (t : EntryState) (p : Pick) (x : Int) : Pick :=
  {p with x := min t.a x.toNat}

theorem back_x {t : EntryState} {p : Pick} {x : Int} (h : 0≤x) :
    ((backPick t p x).x : Int) = min (t.a : Int) x := by
  simp only [backPick]
  have e : (x.toNat : Int)=x := by omega
  by_cases q : t.a≤x.toNat
  · rw [Nat.min_eq_left q]
    simp only [Int.min_def]
    split <;> omega
  · rw [Nat.min_eq_right (by omega : x.toNat≤t.a)]
    simp only [Int.min_def]
    split <;> omega

theorem back_legal {r : Layer} {t : EntryState} {v : State} {p : Pick} {x : Int}
    (g : LegalAF r v p x) (hn : t.need=false) :
    Scan.Legal r t (backPick t p x) := by
  have hx := back_x (t:=t) (p:=p) g.nonneg
  have hu := g.use
  have hav : (backPick t p x).x≤t.a := by exact Nat.min_le_left _ _
  have huse : (backPick t p x).x≤1+p.stop := by
    simp only [Int.min_def] at hx
    split at hx <;> omega
  refine ⟨?_,?_,g.parking,g.bit,g.last,hav,huse,g.release⟩
  · simp [backPick,hn,g.give]
  · simpa [backPick,ds,g.give] using g.capacity

theorem back_fee {r : Layer} {t : EntryState} {v : State} {p : Pick} {x : Int}
    (g : LegalAF r v p x) : localFee r (backPick t p x)≤fee r p x := by
  have hx := back_x (t:=t) (p:=p) g.nonneg
  have le : ((backPick t p x).x : Int)≤x := by
    simp only [Int.min_def] at hx
    split at hx <;> omega
  have hg := g.give
  by_cases hz : p.stop=1
  · by_cases hm : 0<p.m
    · by_cases hx : x<2
      · have e : (backPick t p x).x<2 := by omega
        unfold fee localFee
        simp [backPick,ds,hg,hz,hm,hx] at e ⊢
        simp [e]
      · simp [fee,localFee,backPick,ds,hg,hz,hm,hx]
    · simp [fee,localFee,backPick,ds,hg,hz,hm]
  · simp [fee,localFee,backPick,ds,hg,hz]

theorem norm_net (t : EntryState) : net (norm t)=(t.a:Int)+t.l+t.b := by
  have h := (balance_split t.b).1
  simp only [net,norm]
  omega

theorem out_net (r : Layer) (v : State) (p : Pick) (x : Int) :
    net (out r v p x)=net v+r.realHole.toNat+p.m+p.y-1-p.stop := by
  have h := (balance_split (balance r v p x)).1
  unfold net out
  simp only [State.a,State.b,State.l]
  unfold balance at h ⊢
  split <;> omega

theorem raw_out_net {r : Layer} {t : EntryState} {p : Pick}
    (g : Scan.Legal r t p) (hn : t.need=false) :
    net (norm (Scan.out r t p))=net (norm t)+r.realHole.toNat+p.m+p.y-1-p.stop := by
  rw [norm_out g hn,out_net]

theorem back_dom {r : Layer} {t : EntryState} {v : State} {p : Pick} {x : Int}
    (g : LegalAF r v p x) (hn : t.need=false)
    (rel : Dom (norm t) v) :
    Dom (norm (Scan.out r t (backPick t p x))) (out r v p x) := by
  obtain ⟨hb,hl,he⟩ := rel
  have hx := back_x (t:=t) (p:=p) g.nonneg
  have hv := g.available
  have hs := balance_split t.b
  have old := back_legal (t:=t) g hn
  have hown := own_real old hn
  have hq : balance r v p x ≤ (Scan.out r t (backPick t p x)).b := by
    simp only [norm,net] at hb hl he
    unfold balance Scan.out
    rw [hown]
    simp only [backPick]
    simp only [backPick] at hx
    simp only [Int.min_def] at hx
    split at hx <;> omega
  have hdebt : (norm (Scan.out r t (backPick t p x))).b ≤ (out r v p x).b := by
    simp only [norm,out,Int.max_def]
    repeat' first | omega | split
  have hlock : (norm (Scan.out r t (backPick t p x))).l ≤ (out r v p x).l := by
    simp only [norm] at hl
    simp only [norm,Scan.out,out,backPick,Int.natCast_add]
    split <;> omega
  have hnet : net (norm (Scan.out r t (backPick t p x)))=net (out r v p x) := by
    rw [raw_out_net old hn,out_net]
    simp only [backPick]
    omega
  exact ⟨hdebt,hlock,hnet⟩

theorem dom_cut {u v : State} (h : Dom u v) : cut u≤cut v := by
  obtain ⟨hb,hl,eq⟩ := h
  unfold net at eq
  unfold cut
  omega

theorem finish_back {t : EntryState} {v : State} (g : Finished v)
    (r : Dom (norm t) v) (hn : t.need=false) : Scan.Done t := by
  obtain ⟨va,vl,vb⟩ := g
  obtain ⟨hb,hl,he⟩ := r
  have d := norm_valid t
  have e := balance_split t.b
  unfold Valid norm at d
  simp only [norm,net] at hb hl he d
  simp [Scan.Done,hn]
  omega

theorem run_reverse {t : EntryState} {v : State} {rs : List Layer} {n : Int}
    (g : Run v rs n) (hn : t.need=false) (rel : Dom (norm t) v) :
    ∃ m : Nat, Scan.Run t rs m ∧ (m : Int)≤n := by
  induction g generalizing t with
  | nil h => exact ⟨0,.nil (finish_back h rel hn),by omega⟩
  | @cons v r p x rs n legal tail ih =>
    let q := backPick t p x
    have old := back_legal (t:=t) legal hn
    have h := back_dom (t:=t) legal hn rel
    have nh : (Scan.out r t q).need=false := by simp [Scan.out,hn]
    obtain ⟨m,run,le⟩ := ih nh h
    have c := dom_cut h
    have ce := norm_cut (Scan.out r t q)
    dsimp [q] at ce
    have f := back_fee (t:=t) legal
    exact ⟨_,Scan.Run.cons old run,by rw [Int.natCast_add,Int.natCast_add]; omega⟩

theorem norm_budget_iff {t : EntryState} {rs : List Layer} (hn : t.need=false) (B : Nat) :
    (∃ n≤B, Scan.Run t rs n) ↔ (∃ n≤(B : Int), Run (norm t) rs n) := by
  constructor
  · rintro ⟨n,le,g⟩
    exact ⟨n,by omega,run_forward g hn⟩
  · rintro ⟨n,le,g⟩
    have h : Dom (norm t) (norm t) := by simp [Dom]
    obtain ⟨m,run,hm⟩ := run_reverse g hn h
    exact ⟨m,by omega,run⟩

#print axioms norm_cut
#print axioms norm_out
#print axioms norm_legal
#print axioms norm_fee
#print axioms run_forward
#print axioms back_legal
#print axioms back_fee
#print axioms back_dom
#print axioms run_reverse
#print axioms norm_budget_iff
end AFBridge
end P2775Temporal

namespace P2775Temporal.AFBridge
open Scan

def greedy (r : Layer) (v : State) (p : Pick) : Int :=
  min v.a (1+(p.stop : Int) -
    (if p.stop=1 ∧ p.m>0 ∧ v.b < (r.realHole.toNat : Int)+p.m then 1 else 0))

theorem out_valid {r : Layer} {v : State} {p : Pick} {x : Int}
    (g : LegalAF r v p x) : Valid (out r v p x) := by
  obtain ⟨ha,hl,hb⟩ := g.valid
  have hx := g.available
  have h : 0 ≤ max 0 (balance r v p x) ∧ 0 ≤ max 0 (-(balance r v p x)) :=
    (balance_split _).2.2
  simp only [Valid,out]
  split <;> omega

theorem dom_trans {u v w : State} (a : Dom u v) (b : Dom v w) : Dom u w := by
  obtain ⟨ab,al,ae⟩ := a
  obtain ⟨bb,bl,be⟩ := b
  exact ⟨by omega,by omega,ae.trans be⟩

theorem legal_copy {r : Layer} {u v : State} {p : Pick} {x : Int}
    (g : LegalAF r v p x) (hu : Valid u) :
    LegalAF r u p (min u.a x) := by
  have ha := hu.1
  have hx := g.nonneg
  have huse := g.use
  refine ⟨hu,g.give,g.capacity,g.parking,g.bit,g.last,?_,?_,?_,g.release⟩
  all_goals simp only [Int.min_def] <;> split <;> omega

theorem dom_copy {r : Layer} {u v : State} {p : Pick} {x : Int}
    (g : LegalAF r v p x) (_hu : Valid u) (h : Dom u v) :
    Dom (out r u p (min u.a x)) (out r v p x) := by
  obtain ⟨hb,hl,he⟩ := h
  have hx := g.available
  have hb' : balance r v p x ≤ balance r u p (min u.a x) := by
    unfold balance net at *
    simp only [Int.min_def]
    split <;> omega
  refine ⟨?_,?_,?_⟩
  · simp only [out,Int.max_def]
    repeat' first | omega | split
  · simp only [out]
    split <;> omega
  · rw [out_net,out_net,he]

theorem fee_mono {r : Layer} {p : Pick} {x y : Int} (h : x≤y) :
    fee r p x ≤ fee r p y := by
  unfold fee
  repeat' first | omega | split

theorem greedy_legal {r : Layer} {v : State} {p : Pick} {x : Int}
    (g : LegalAF r v p x) : LegalAF r v p (greedy r v p) := by
  have ho := g.valid.1
  have hb := g.bit
  refine ⟨g.valid,g.give,g.capacity,g.parking,g.bit,g.last,?_,?_,?_,g.release⟩
  all_goals unfold greedy <;> simp only [Int.min_def] <;>
    repeat' first | omega | split

theorem greedy_dom {r : Layer} {v : State} {p : Pick} {x : Int}
    (g : LegalAF r v p x) : Dom (out r v p (greedy r v p)) (out r v p x) := by
  have hx := g.available
  have hu := g.use
  have hbit := g.bit
  refine ⟨?_,?_,?_⟩
  · simp only [out,balance,greedy,Int.min_def,Int.max_def]
    repeat' first | omega | split
  · simp only [out]
    omega
  · rw [out_net,out_net]

theorem greedy_step_cost {r : Layer} {v : State} {p : Pick} {x : Int}
    (g : LegalAF r v p x) :
    (fee r p (greedy r v p) : Int)+cut (out r v p (greedy r v p)) ≤
      (fee r p x : Int)+cut (out r v p x) := by
  have hx := g.available
  have hu := g.use
  have hbit := g.bit
  have h := greedy_dom g
  have cutLe := dom_cut h
  by_cases cond : p.stop=1 ∧ p.m>0
  · obtain ⟨hz,hm⟩ := cond
    by_cases hC : v.b < (r.realHole.toNat : Int)+p.m
    · have eq : greedy r v p = min v.a 1 := by simp [greedy,hz,hm,hC]
      have hv := g.valid.1
      have small : greedy r v p < 2 := by
        rw [eq]; simp only [Int.min_def]; split <;> omega
      have f : fee r p (greedy r v p) ≤ fee r p x := by
        by_cases hx2 : x<2 <;> simp [fee,hz,hm,small,hx2] <;> omega
      omega
    · have eq : greedy r v p = min v.a 2 := by simp [greedy,hz,hm,hC]
      have le : x≤greedy r v p := by
        rw [eq]; simp only [Int.min_def]; split <;> omega
      by_cases hx2 : x<2
      · by_cases hg2 : greedy r v p<2
        · have f : fee r p (greedy r v p)=fee r p x := by simp [fee,hz,hm,hx2,hg2]
          omega
        · have bG : (out r v p (greedy r v p)).b + 1 ≤ (out r v p x).b := by
            simp only [out,balance,hz,Int.max_def]
            repeat' first | omega | split
          have sameNet := h.2.2
          unfold net at sameNet
          unfold cut
          have f : fee r p (greedy r v p)≤fee r p x+2 := by
            simp [fee,hz,hm,hx2,hg2]
            omega
          omega
      · have f : fee r p (greedy r v p)=fee r p x := by
          have hG : ¬greedy r v p<2 := by omega
          simp [fee,hz,hm,hx2,hG]
        omega
  · have f : fee r p (greedy r v p)=fee r p x := by
      by_cases hz : p.stop=1
      · have hm : ¬0<p.m := by simp [hz] at cond; omega
        simp [fee,hz,hm]
      · simp [fee,hz]
    omega

inductive GreedyRun : State → List Layer → Int → Prop where
  | nil {t} : Finished t → GreedyRun t [] 0
  | cons {t r p rs n} : LegalAF r t p (greedy r t p) →
      GreedyRun (out r t p (greedy r t p)) rs n →
      GreedyRun t (r::rs) ((fee r p (greedy r t p) : Int)+cut (out r t p (greedy r t p))+n)

theorem greedy_sound {t : State} {rs : List Layer} {n : Int}
    (g : GreedyRun t rs n) : Run t rs n := by
  induction g with
  | nil h => exact .nil h
  | cons h _ ih => exact .cons h ih

theorem greedy_complete {u v : State} {rs : List Layer} {n : Int}
    (g : Run v rs n) (hu : Valid u) (d : Dom u v) :
    ∃ k≤n, GreedyRun u rs k := by
  induction g generalizing u with
  | nil h =>
    obtain ⟨ha,hl,hb⟩ := hu
    obtain ⟨va,vl,vb⟩ := h
    obtain ⟨db,dl,dn⟩ := d
    have fin : Finished u := by unfold Finished; unfold net at dn; omega
    exact ⟨0,by omega,.nil fin⟩
  | @cons v r p x rs n legal tail ih =>
    have copy := legal_copy legal hu
    have glegal := greedy_legal copy
    have gd := dom_trans (greedy_dom copy) (dom_copy legal hu d)
    have cc := dom_cut (dom_copy legal hu d)
    have ff := fee_mono (r:=r) (p:=p) (x:=min u.a x) (y:=x) (by simp only [Int.min_def]; split <;> omega)
    have cg := greedy_step_cost copy
    obtain ⟨k,hk,run⟩ := ih (out_valid glegal) gd
    refine ⟨_,?_,.cons glegal run⟩
    omega

theorem greedy_budget_iff {v : State} {rs : List Layer} (hv : Valid v) (B : Int) :
    (∃ n≤B, Run v rs n) ↔ (∃ n≤B, GreedyRun v rs n) := by
  constructor
  · rintro ⟨n,le,run⟩
    have d : Dom v v := by simp [Dom]
    obtain ⟨k,hk,g⟩ := greedy_complete run hv d
    exact ⟨k,by omega,g⟩
  · rintro ⟨n,le,g⟩
    exact ⟨n,le,greedy_sound g⟩

theorem norm_greedy_budget_iff {t : EntryState} {rs : List Layer} (hn : t.need=false) (B : Nat) :
    (∃ n≤B, Scan.Run t rs n) ↔ (∃ n≤(B:Int), GreedyRun (norm t) rs n) :=
  (norm_budget_iff hn B).trans (greedy_budget_iff (norm_valid t) B)

#print axioms greedy_dom
#print axioms greedy_step_cost
#print axioms greedy_complete
#print axioms greedy_budget_iff
#print axioms norm_greedy_budget_iff
end P2775Temporal.AFBridge

namespace P2775Temporal.AFBridge
open Scan

def absorbOne (t : EntryState) : EntryState :=
  {t with a := t.a+1, b := t.b-1}

def addUse (p : Pick) : Pick := {p with x := p.x+1}

theorem absorb_cut {t : EntryState} (hp : 0<t.b) :
    Scan.cut (absorbOne t)=Scan.cut t := by
  simp only [Scan.cut,absorbOne]
  omega

theorem absorb_legal {r : Layer} {t : EntryState} {p : Pick} (g : Scan.Legal r t p) :
    Scan.Legal r (absorbOne t) p := by
  have ha := g.available
  exact ⟨g.debit,g.capacity,g.parking,g.bit,g.last,by simp [absorbOne]; omega,g.use,g.release⟩

theorem absorb_out {r : Layer} {t : EntryState} {p : Pick} (g : Scan.Legal r t p) :
    Scan.out r (absorbOne t) p = absorbOne (Scan.out r t p) := by
  have ha := g.available
  simp [Scan.out,absorbOne,Scan.own]
  omega

theorem absorb_use {r : Layer} {t : EntryState} {p : Pick} (g : Scan.Legal r t p)
    (hp : 0<t.b) (h : (Scan.out r t p).b≤0) :
    Scan.Legal r (absorbOne t) (addUse p) ∧
    Scan.out r (absorbOne t) (addUse p)=Scan.out r t p ∧
    Scan.localFee r (addUse p)=Scan.localFee r p := by
  have ha := g.available
  have hx := g.use
  have bit := g.bit
  have h' : t.b+(Scan.own r t p : Int)+p.m-1-p.stop+p.x≤0 := h
  have use : p.x+1≤1+p.stop := by omega
  have legal : Scan.Legal r (absorbOne t) (addUse p) :=
    ⟨g.debit,g.capacity,g.parking,g.bit,g.last,by simp [addUse,absorbOne]; omega,use,g.release⟩
  refine ⟨legal,?_,?_⟩
  · simp [Scan.out,absorbOne,addUse,Scan.own,Scan.dc]
    omega

  · have e : (p.stop=1 ∧ p.m>0 ∧ (addUse p).x<1+(addUse p).stop) ↔
        (p.stop=1 ∧ p.m>0 ∧ p.x<1+p.stop) := by
      simp only [addUse]
      omega
    unfold Scan.localFee
    have e' : Scan.ds r (addUse p)=Scan.ds r p := rfl
    rw [e']
    simp only [addUse] at e
    simp only [addUse,e]

theorem absorb_run {t : EntryState} {rs : List Layer} {n : Nat}
    (g : Scan.Run t rs n) (hp : 0<t.b) :
    Scan.Run (absorbOne t) rs n := by
  induction g with
  | nil h => have eq:=h.2.2.1; omega
  | @cons t r p rs n legal tail ih =>
    by_cases h : 0<(Scan.out r t p).b
    · have eq := absorb_out legal
      have rn := ih h
      have c := absorb_cut h
      rw [← eq] at rn c
      rw [← c]
      exact .cons (absorb_legal legal) rn
    · obtain ⟨g,e,f⟩ := absorb_use legal hp (by omega)
      rw [← e] at tail
      rw [← e,← f]
      exact .cons g tail

#print axioms absorb_cut
#print axioms absorb_use
#print axioms absorb_run
end P2775Temporal.AFBridge

namespace P2775Temporal.AFBridge
open Scan

def pending (t : EntryState) : EntryState := {t with b:=t.b+1, need:=true}

def donatePick (r : Layer) (p : Pick) : Pick :=
  {p with give:=1, m:=p.m-(if r.realHole then 0 else 1)}

theorem pending_cut {t : EntryState} (neg : t.b<0) :
    Scan.cut (pending t)+1=Scan.cut t := by
  simp only [pending,Scan.cut]
  omega

theorem pending_pass {r : Layer} {t : EntryState} {p : Pick}
    (g : Scan.Legal r t p) (hn : t.need=false) (later : 1<r.idx) :
    Scan.Legal r (pending t) p ∧ Scan.out r (pending t) p=pending (Scan.out r t p) := by
  have hg := no_give g hn
  have legal : Scan.Legal r (pending t) p :=
    ⟨by simp [pending,hg],g.capacity,g.parking,g.bit,g.last,g.available,g.use,g.release⟩
  refine ⟨legal,?_⟩
  simp [Scan.out,Scan.own,Scan.dc,pending,hg,hn,show r.idx≠1 by omega]
  omega

theorem donate_crossing {r : Layer} {t : EntryState} {p : Pick}
    (g : Scan.Legal r t p) (hn : t.need=false) (later : 1<r.idx)
    (neg : t.b<0) (crossing : 0≤(Scan.out r t p).b) :
    Scan.Legal r (pending t) (donatePick r p) ∧
    Scan.out r (pending t) (donatePick r p)=Scan.out r t p ∧
    Scan.localFee r (donatePick r p)≤Scan.localFee r p+(r.idx-1) := by
  have hg := no_give g hn
  have hr := own_real g hn
  have hC : 0≤t.b+(r.realHole.toNat : Int)+p.m-1-p.stop+p.x := by
    simpa only [Scan.out,hr] using crossing
  have hx := g.use
  have hd := g.capacity
  have mcap : p.m≤r.side.length := by omega
  have nm : (r.realHole=false → 1≤p.m) := by
    intro hr
    simp [hr] at hC
    omega
  have discount : (p.stop=1 ∧ p.m>0 ∧ p.x<1+p.stop) ↔
      (p.stop=1 ∧ (donatePick r p).m>0 ∧ p.x<1+p.stop) := by
    cases e : r.realHole
    · simp [e] at hC
      simp [donatePick,e]
      omega
    · simp [donatePick,e]
  have capEq : (donatePick r p).m+Scan.ds r (donatePick r p)=p.m := by
    cases e : r.realHole
    · have h := nm e
      simp [donatePick,Scan.ds,Scan.dc,e]
      omega
    · simp [donatePick,Scan.ds,Scan.dc,e]
  have legal : Scan.Legal r (pending t) (donatePick r p) :=
    ⟨by simp [pending,donatePick],by rw [capEq]; exact mcap,g.parking,g.bit,g.last,g.available,g.use,g.release⟩
  refine ⟨legal,?_,?_⟩
  · cases e : r.realHole
    · have h := nm e
      simp [Scan.out,Scan.own,Scan.dc,pending,donatePick,hn,hg,e,show r.idx≠1 by omega]
      omega
    · simp [Scan.out,Scan.own,Scan.dc,pending,donatePick,hn,hg,e,show r.idx≠1 by omega]
  · have ds0 : Scan.ds r p=0 := by simp [Scan.ds,hg]
    unfold Scan.localFee
    rw [capEq,ds0,Nat.add_zero]
    simp only [donatePick] at discount
    simp only [donatePick,hg,Nat.zero_mul,Nat.one_mul,Nat.add_zero]
    by_cases h : p.stop=1 ∧ p.m>0 ∧ p.x<1+p.stop
    · have h' := discount.mp h
      simp [h,h'] <;> omega
    · have h' := fun q => h (discount.mpr q)
      simp [h,h'] <;> omega

theorem unprepay {t : EntryState} {rs : List Layer} {n : Nat}
    (g : Scan.Run t rs n) (hn : t.need=false) (neg : t.b<0)
    (later : 1<i) (order : Scan.Consecutive i rs) :
    ∃ m, Scan.Run (pending t) rs m ∧ m≤n+(i-1) := by
  induction g generalizing i with
  | nil h =>
    have eq := h.2.2.1
    omega
  | @cons t r p rs n legal tail ih =>
    obtain ⟨eq,rest⟩ := Scan.consecutive_cons.mp order
    have nh : (Scan.out r t p).need=false := by simp [Scan.out,hn]
    by_cases keep : (Scan.out r t p).b<0
    · obtain ⟨leg,outEq⟩ := pending_pass legal hn (by omega)
      obtain ⟨m,gm,le⟩ := ih nh keep (by omega) rest
      have c := pending_cut keep
      rw [← outEq] at gm c
      exact ⟨_,.cons leg gm,by omega⟩
    · obtain ⟨leg,outEq,fee⟩ := donate_crossing legal hn (by omega) neg (by omega)
      rw [← outEq] at tail
      exact ⟨_,.cons leg tail,by rw [outEq]; omega⟩

#print axioms pending_cut
#print axioms pending_pass
#print axioms donate_crossing
#print axioms unprepay
end P2775Temporal.AFBridge

namespace P2775Temporal.AFBridge
open Scan

def probeQ (t : EntryState) : Nat := if t.b=0 then 1 else 0

def probeSeed (t : EntryState) : EntryState :=
  ⟨t.a+probeQ t,t.l,t.b-probeQ t,false⟩

def shiftFirst (r : Layer) (t : EntryState) (p : Pick) : Bool :=
  decide (t.b=0 ∧ 0<(Scan.out r t p).b)

def extraFirst (r : Layer) (t : EntryState) (p : Pick) : Nat :=
  if shiftFirst r t p then 0 else probeQ t

def firstPick (r : Layer) (t : EntryState) (p : Pick) : Pick :=
  {p with give:=0,m:=p.m+p.give,x:=p.x+extraFirst r t p}

def shiftedOut (r : Layer) (t : EntryState) (p : Pick) : EntryState :=
  if shiftFirst r t p then absorbOne (Scan.out r t p) else Scan.out r t p

def firstResult (r : Layer) (t : EntryState) (p : Pick) : EntryState :=
  if p.give=0 then Scan.prepaid (shiftedOut r t p) else shiftedOut r t p

theorem first_own {r : Layer} {t : EntryState} {p : Pick}
    (hn : t.need=true) (hr : r.realHole=false) (hi : r.idx=1) :
    Scan.own r t p=1 := by simp [Scan.own,Scan.dc,hn,hr,hi]

theorem seed_negative {t : EntryState} (hb : t.b≤0) : (probeSeed t).b<0 := by
  simp [probeSeed,probeQ]
  split <;> omega

theorem first_extra_le (r : Layer) (t : EntryState) (p : Pick) :
    extraFirst r t p≤probeQ t ∧ probeQ t≤1 := by
  unfold extraFirst probeQ
  repeat' first | omega | split

theorem first_extra_pos {r : Layer} {t : EntryState} {p : Pick}
    (h : extraFirst r t p>0) : t.b=0 ∧ (Scan.out r t p).b≤0 := by
  unfold extraFirst shiftFirst probeQ at h
  split at h <;> simp_all <;> split at h <;> omega

theorem first_forward_legal {r : Layer} {t : EntryState} {p : Pick}
    (g : Scan.Legal r t p) (hn : t.need=true) (hr : r.realHole=false) (hi : r.idx=1) :
    Scan.Legal r (probeSeed t) (firstPick r t p) := by
  have hg := g.capacity
  have hu := g.use
  have ha := g.available
  have h1 := first_extra_le r t p
  have own := first_own (p:=p) hn hr hi
  have use : p.x+extraFirst r t p≤1+p.stop := by
    by_cases h : extraFirst r t p=0
    · omega
    · obtain ⟨eq,low⟩ := first_extra_pos (by omega : extraFirst r t p>0)
      simp only [Scan.out,own] at low
      omega
  refine ⟨?_,?_,g.parking,g.bit,g.last,?_,use,g.release⟩
  · simp [probeSeed,firstPick]
  · simpa [firstPick,Scan.ds,Scan.dc,hr] using hg
  · simp [probeSeed,firstPick]
    omega

theorem first_forward_out {r : Layer} {t : EntryState} {p : Pick}
    (g : Scan.Legal r t p) (hn : t.need=true) (hr : r.realHole=false) (hi : r.idx=1) :
    Scan.out r (probeSeed t) (firstPick r t p)=firstResult r t p := by
  have hg := g.debit
  simp [hn] at hg
  have ha := g.available
  have own := first_own (p:=p) hn hr hi
  by_cases hb : t.b=0 <;>
    by_cases hpos : 0<(Scan.out r t p).b <;>
    rcases (show p.give=0 ∨ p.give=1 by omega) with hG | hG
  all_goals have sh := (show shiftFirst r t p=decide (t.b=0 ∧ 0<(Scan.out r t p).b) from rfl)
  all_goals simp [hb,hpos] at sh
  all_goals simp [probeSeed,probeQ,firstPick,extraFirst,shiftedOut,firstResult,sh,
    hb,hG,Scan.out,Scan.own,Scan.dc,Scan.prepaid,absorbOne,hr,hi,hn] <;> omega

theorem first_forward_fee {r : Layer} {t : EntryState} {p : Pick}
    (_g : Scan.Legal r t p) (hn : t.need=true) (hr : r.realHole=false) (hi : r.idx=1) :
    Scan.localFee r (firstPick r t p)≤Scan.localFee r p := by
  have h1 := first_extra_le r t p
  have own := first_own (p:=p) hn hr hi
  have discount : (p.stop=1 ∧ p.m>0 ∧ p.x<1+p.stop) →
      (p.stop=1 ∧ p.m+p.give>0 ∧ p.x+extraFirst r t p<1+p.stop) := by
    intro ⟨hz,hm,hx⟩
    by_cases h : extraFirst r t p=0
    · omega
    · obtain ⟨eq,low⟩ := first_extra_pos (by omega : extraFirst r t p>0)
      simp [Scan.out,own,hz] at low
      omega
  unfold Scan.localFee
  simp [firstPick,Scan.ds,Scan.dc,hr,hi]
  repeat' first | omega | split

theorem shifted_run {r : Layer} {t : EntryState} {p : Pick} {rs : List Layer} {n : Nat}
    (g : Scan.Run (Scan.out r t p) rs n) :
    Scan.Run (shiftedOut r t p) rs n ∧ Scan.cut (shiftedOut r t p)=Scan.cut (Scan.out r t p) := by
  unfold shiftedOut
  by_cases h : shiftFirst r t p=true
  · have hp : 0<(Scan.out r t p).b := by
      simp [shiftFirst] at h
      exact h.2
    simp [h,absorb_cut hp,absorb_run g hp]
  · simp [h,g]

theorem probe_forward {r : Layer} {t : EntryState} {rs : List Layer} {n : Nat}
    (g : Scan.Run t (r::rs) n) (hn : t.need=true) (hr : r.realHole=false) (hi : r.idx=1)
    (order : Scan.Consecutive 2 rs) :
    ∃ k≤n, Scan.Run (probeSeed t) (r::rs) k := by
  cases g with
  | @cons _ _ p _ m legal tail =>
    have new := first_forward_legal legal hn hr hi
    have eq := first_forward_out legal hn hr hi
    have fee := first_forward_fee legal hn hr hi
    obtain ⟨run,ce⟩ := shifted_run tail
    by_cases hG : p.give=0
    · have hn' : (shiftedOut r t p).need=true := by
        unfold shiftedOut
        split <;> simp [absorbOne,Scan.out,hn,hG]
      obtain ⟨f,rf,le⟩ := Scan.Run.prepay run hn' (by decide : 1<2) order
      have c := Scan.prepaid_cut (shiftedOut r t p)
      have eq' : Scan.out r (probeSeed t) (firstPick r t p)=Scan.prepaid (shiftedOut r t p) := by
        simpa [firstResult,hG] using eq
      rw [← eq'] at rf c
      exact ⟨_,by omega,.cons new rf⟩
    · have eq' : Scan.out r (probeSeed t) (firstPick r t p)=shiftedOut r t p := by
        simpa [firstResult,hG] using eq
      rw [← eq'] at run ce
      exact ⟨_,by omega,.cons new run⟩

#print axioms first_forward_legal
#print axioms first_forward_out
#print axioms first_forward_fee
#print axioms shifted_run
#print axioms probe_forward
end P2775Temporal.AFBridge

namespace P2775Temporal.AFBridge
open Scan

def crossFirst (r : Layer) (t : EntryState) (p : Pick) : Bool :=
  decide (0≤(Scan.out r (probeSeed t) p).b)

def donorBit (r : Layer) (t : EntryState) (p : Pick) : Nat :=
  if crossFirst r t p then 1 else 0

def backProbePick (r : Layer) (t : EntryState) (p : Pick) : Pick :=
  {p with give:=donorBit r t p,m:=p.m-donorBit r t p,x:=p.x-probeQ t}

def backProbeResult (r : Layer) (t : EntryState) (p : Pick) : EntryState :=
  if crossFirst r t p then Scan.out r (probeSeed t) p else pending (Scan.out r (probeSeed t) p)

theorem reverse_cross_mass {r : Layer} {t : EntryState} {p : Pick}
    (g : Scan.Legal r (probeSeed t) p) (hb : t.b≤0) (hr : r.realHole=false)
    (h : crossFirst r t p=true) :
    1≤p.m ∧ (p.x<1+p.stop → 2≤p.m) := by
  have neg := seed_negative hb
  have hu := g.use
  have own := own_real g rfl
  have cross : 0≤(Scan.out r (probeSeed t) p).b := by simpa [crossFirst] using h
  simp [Scan.out,own,hr] at cross
  omega

theorem donor_le_m {r : Layer} {t : EntryState} {p : Pick}
    (g : Scan.Legal r (probeSeed t) p) (hb : t.b≤0) (hr : r.realHole=false) :
    donorBit r t p≤p.m := by
  unfold donorBit
  split
  · have h := reverse_cross_mass g hb hr (by assumption)
    omega
  · omega

theorem back_probe_legal {r : Layer} {t : EntryState} {p : Pick}
    (g : Scan.Legal r (probeSeed t) p) (hn : t.need=true) (hb : t.b≤0)
    (hr : r.realHole=false) (hx : probeQ t≤p.x) :
    Scan.Legal r t (backProbePick r t p) := by
  have h := donor_le_m g hb hr
  have hp := g.capacity
  have ha := g.available
  have hu := g.use
  have one : donorBit r t p≤1 := by unfold donorBit; split <;> omega
  refine ⟨?_,?_,g.parking,g.bit,g.last,?_,?_,g.release⟩
  · simp [backProbePick,hn,one]
  · simp [backProbePick,Scan.ds,Scan.dc,hr]
    omega
  · simp [probeSeed] at ha
    simp [backProbePick]
    omega
  · simp [backProbePick]
    omega

theorem back_probe_out {r : Layer} {t : EntryState} {p : Pick}
    (g : Scan.Legal r (probeSeed t) p) (hn : t.need=true) (hb : t.b≤0)
    (hr : r.realHole=false) (hi : r.idx=1) (hx : probeQ t≤p.x) :
    Scan.out r t (backProbePick r t p)=backProbeResult r t p := by
  have dm := donor_le_m g hb hr
  have ha := g.available
  have hg := no_give g rfl
  have own := own_real g rfl
  by_cases hc : crossFirst r t p=true
  · have hm : 1≤p.m := (reverse_cross_mass g hb hr hc).1
    simp [probeSeed] at ha
    simp [backProbePick,backProbeResult,donorBit,hc,Scan.out,Scan.own,Scan.dc,pending,probeSeed,hr,hi,hn,hg]
    omega
  · simp [probeSeed] at ha
    simp [backProbePick,backProbeResult,donorBit,hc,Scan.out,Scan.own,Scan.dc,pending,probeSeed,hr,hi,hn,hg]
    omega

theorem back_probe_fee {r : Layer} {t : EntryState} {p : Pick}
    (g : Scan.Legal r (probeSeed t) p) (hb : t.b≤0) (hr : r.realHole=false) (hi : r.idx=1) :
    Scan.localFee r (backProbePick r t p)≤Scan.localFee r p := by
  have dm := donor_le_m g hb hr
  have hg := no_give g rfl
  have discount : (p.stop=1 ∧ p.m>0 ∧ p.x<1+p.stop) →
      (p.stop=1 ∧ p.m-donorBit r t p>0 ∧ p.x-probeQ t<1+p.stop) := by
    intro ⟨hz,hm,hx⟩
    by_cases hc : crossFirst r t p=true
    · have hm2 := (reverse_cross_mass g hb hr hc).2 hx
      simp [donorBit,hc]
      omega
    · simp [donorBit,hc]
      omega
  unfold Scan.localFee
  simp [backProbePick,Scan.ds,Scan.dc,hr,hi,hg,Nat.sub_add_cancel dm]
  repeat' first | omega | split

theorem probe_reverse_raw {r : Layer} {t : EntryState} {p : Pick} {rs : List Layer} {n : Nat}
    (g : Scan.Legal r (probeSeed t) p) (tail : Scan.Run (Scan.out r (probeSeed t) p) rs n)
    (hn : t.need=true) (hb : t.b≤0) (hr : r.realHole=false) (hi : r.idx=1)
    (hx : probeQ t≤p.x) (order : Scan.Consecutive 2 rs) :
    ∃ k≤Scan.localFee r p+Scan.cut (Scan.out r (probeSeed t) p)+n, Scan.Run t (r::rs) k := by
  have legal := back_probe_legal g hn hb hr hx
  have eq := back_probe_out g hn hb hr hi hx
  have fee := back_probe_fee g hb hr hi
  by_cases hc : crossFirst r t p=true
  · have e' : Scan.out r t (backProbePick r t p)=Scan.out r (probeSeed t) p := by
      simpa [backProbeResult,hc] using eq
    rw [← e'] at tail
    exact ⟨_,by rw [e']; omega,.cons legal tail⟩
  · have neg : (Scan.out r (probeSeed t) p).b<0 := by
      simpa [crossFirst] using hc
    have nh : (Scan.out r (probeSeed t) p).need=false := by simp [Scan.out,probeSeed]
    obtain ⟨m,run,le⟩ := unprepay tail nh neg (by decide : 1<2) order
    have e' : Scan.out r t (backProbePick r t p)=pending (Scan.out r (probeSeed t) p) := by
      simpa [backProbeResult,hc] using eq
    have fee' := pending_cut neg
    rw [← e'] at run fee'
    exact ⟨_,by omega,.cons legal run⟩

theorem probe_greedy_x {r : Layer} {t : EntryState} {p : Pick} (hb : t.b≤0)
    (g : LegalAF r (norm (probeSeed t)) p (greedy r (norm (probeSeed t)) p)) :
      (probeQ t : Int)≤greedy r (norm (probeSeed t)) p := by
  have neg := seed_negative hb
  have hp := g.bit
  have a : (norm (probeSeed t)).a=(t.a : Int)+probeQ t := by
    have e : max 0 (probeSeed t).b=0 := by
      simp only [Int.max_def]
      split <;> omega
    change ((probeSeed t).a : Int)+max 0 (probeSeed t).b=(t.a : Int)+probeQ t
    rw [e]
    simp [probeSeed]
  by_cases h : t.b=0
  · have a' : 1≤(norm (probeSeed t)).a := by simp [a,probeQ,h] <;> omega
    unfold greedy
    simp only [probeQ,h,if_pos,Int.natCast_one,Int.min_def]
    repeat' first | omega | split
  · simpa [probeQ,h] using g.nonneg

theorem probe_reverse {r : Layer} {t : EntryState} {rs : List Layer} {n : Int}
    (g : GreedyRun (norm (probeSeed t)) (r::rs) n)
    (hn : t.need=true) (hb : t.b≤0) (hr : r.realHole=false) (hi : r.idx=1)
    (order : Scan.Consecutive 2 rs) :
    ∃ k : Nat, (k : Int)≤n ∧ Scan.Run t (r::rs) k := by
  cases g with
  | @cons _ _ p _ m legal tail =>
    let v := norm (probeSeed t)
    let x := greedy r v p
    let q := backPick (probeSeed t) p x
    have hx : (q.x : Int)=min ((probeSeed t).a : Int) x := back_x (t:=probeSeed t) (p:=p) legal.nonneg
    have neg := seed_negative hb
    have e : max 0 (probeSeed t).b=0 := by
      simp only [Int.max_def]
      split <;> omega
    have ea : v.a=((probeSeed t).a : Int) := by simp [v,norm,e]
    have hu := legal.available
    have xeq : (q.x : Int)=x := by
      change x≤v.a at hu
      rw [ea] at hu
      rw [hx]
      simp only [Int.min_def]
      split <;> omega
    have qx : probeQ t≤q.x := by
      have h := probe_greedy_x hb legal
      change (probeQ t : Int)≤x at h
      omega
    have dom : Dom (norm (probeSeed t)) v := by simp [v,Dom]
    have oldLegal := back_legal (t:=probeSeed t) legal rfl
    have d := back_dom (t:=probeSeed t) legal rfl dom
    have nh : (Scan.out r (probeSeed t) q).need=false := by simp [Scan.out,probeSeed]
    obtain ⟨k,run,le⟩ := run_reverse (greedy_sound tail) nh d
    have c := dom_cut d
    have ce := norm_cut (Scan.out r (probeSeed t) q)
    have f := back_fee (t:=probeSeed t) legal
    change Scan.localFee r q ≤ fee r p x at f
    change cut (norm (Scan.out r (probeSeed t) q))≤cut (out r v p x) at c
    obtain ⟨z,bound,run'⟩ := probe_reverse_raw oldLegal run hn hb hr hi qx order
    change z≤Scan.localFee r q+Scan.cut (Scan.out r (probeSeed t) q)+k at bound
    exact ⟨z,by change (z:Int)≤(fee r p x : Int)+cut (out r v p x)+m; omega,run'⟩

theorem probe_budget_iff {r : Layer} {t : EntryState} {rs : List Layer}
    (hn : t.need=true) (hb : t.b≤0) (hr : r.realHole=false) (hi : r.idx=1)
    (order : Scan.Consecutive 2 rs) (B : Nat) :
    (∃ n≤B, Scan.Run t (r::rs) n) ↔
    (∃ n≤(B : Int), GreedyRun (norm (probeSeed t)) (r::rs) n) := by
  constructor
  · rintro ⟨n,le,g⟩
    obtain ⟨k,hk,run⟩ := probe_forward g hn hr hi order
    exact (norm_greedy_budget_iff (t:=probeSeed t) rfl B).mp ⟨k,by omega,run⟩
  · rintro ⟨n,le,g⟩
    obtain ⟨k,hk,run⟩ := probe_reverse g hn hb hr hi order
    exact ⟨k,by omega,run⟩

#print axioms back_probe_legal
#print axioms back_probe_out
#print axioms back_probe_fee
#print axioms probe_reverse_raw
#print axioms probe_greedy_x
#print axioms probe_reverse
#print axioms probe_budget_iff
end P2775Temporal.AFBridge

namespace P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged Scan

theorem offer_flags {T : RootedTree} {s p : Nat} {A : Holes} {t : EntryState}
    (o : ArithmeticOffer T s A t p) :
    t.b≤0 ∧ (t.need=true → A (T.par s)=false) := by
  rcases o with ⟨h,_,b,_,_⟩ | ⟨y,h,m,g,base,r,z,f,allowed,b,adm,price⟩
  · simp [h,b]
  · refine ⟨by omega,?_⟩
    intro need
    generalize eq : t.need=v at f
    rw [need] at eq
    cases f <;> simp_all

theorem rows_first {T : RootedTree} {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) :
    ∃ r rs, Scan.rows T s A=r::rs ∧ r.idx=1 ∧
      r.realHole=A (T.par s) ∧ Scan.Consecutive 2 rs := by
  have e := T.depth_step s vs ns
  refine ⟨Scan.row T s A 1, (List.range' 2 (T.dep (T.par s))).map (Scan.row T s A), ?_,rfl,rfl,?_⟩
  · simp [Scan.rows,e,List.range'_succ]
  · simp [Scan.Consecutive,Scan.row,List.map_map,Function.comp_def]

def initial (t : EntryState) : State :=
  norm (if t.need then probeSeed t else t)

theorem entry_budget_iff {T : RootedTree} {s p : Nat} {A : Holes} {t : EntryState}
    (vs : T.valid s) (ns : s≠T.root) (o : ArithmeticOffer T s A t p) (B : Nat) :
    (∃ n≤B, Scan.Run t (Scan.rows T s A) n) ↔
    (∃ n≤(B : Int), GreedyRun (initial t) (Scan.rows T s A) n) := by
  obtain ⟨hb,flag⟩ := offer_flags o
  cases hn : t.need
  · simpa [initial,hn] using norm_greedy_budget_iff (rs:=Scan.rows T s A) hn B
  · obtain ⟨r,rs,eq,hi,hr,order⟩ := rows_first (A:=A) vs ns
    have h := flag hn
    have hreal : r.realHole=false := hr.trans h
    simpa [initial,hn,eq] using probe_budget_iff hn hb hreal hi order B

def AFBudget (T : RootedTree) (W : World) (B : Nat) :=
    ∃ (t : EntryState) (p f : Nat), ArithmeticOffer T W.robot W.holes t p ∧
      (∃ n≤(f : Int), GreedyRun (initial t) (Scan.rows T W.robot W.holes) n) ∧
      p+f+T.dep W.robot≤B

theorem scan_af_iff {T : RootedTree} {W : World}
    (vs : T.valid W.robot) (ns : W.robot≠T.root) (B : Nat) :
    Scan.ScanBudget T W B ↔ AFBudget T W B := by
  constructor
  · rintro ⟨t,p,f,offer,run,le⟩
    exact ⟨t,p,f,offer,(entry_budget_iff vs ns offer f).mp ⟨f,by omega,run⟩,le⟩
  · rintro ⟨t,p,f,offer,run,le⟩
    obtain ⟨n,hn,g⟩ := (entry_budget_iff vs ns offer f).mpr run
    exact ⟨t,p,n,offer,g,by omega⟩

theorem solves_af_iff {T : RootedTree} {W : World}
    (vs : T.valid W.robot) (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true)
    (B : Nat) : SolvesWithin T W B ↔ W.robot=T.root ∨ (W.robot≠T.root ∧ AFBudget T W B) := by
  rw [Scan.scan_budget_iff vs va ha B]
  exact or_congr_right (and_congr_right fun ns => scan_af_iff vs ns B)

#print axioms offer_flags
#print axioms rows_first
#print axioms entry_budget_iff
#print axioms scan_af_iff
#print axioms solves_af_iff
end P2775Temporal.AFBridge
