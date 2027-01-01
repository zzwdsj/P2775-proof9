import StaticRankArray
namespace StaticPoolBounds
open StaticRankAudit StaticRankArray

structure Pool where
  nh : Nat
  nw : Nat
  mlo : Nat
  mhi : Nat
  cap : Nat

def Valid (p : Pool) := p.mlo≤p.mhi ∧ p.mhi≤p.nh+p.nw
def Hlo (p : Pool) := p.nh-p.mhi
def Hhi (p : Pool) := min p.nh (p.nh-p.mlo+p.cap)
def Wlo (p : Pool) := p.mlo-p.nh
def Whi (p : Pool) := p.mhi-p.nh
def Tophi (p : Pool) := min p.cap (Whi p)
def a (p : Pool) (m : Nat) := min m p.nh
def b (p : Pool) (m : Nat) := m-p.nh
def skip (p : Pool) (m : Nat) := p.nh-a p m

theorem windows_valid {p} (hp : Valid p) :
    Hlo p≤Hhi p ∧ Hhi p≤p.nh ∧
    Wlo p≤Whi p ∧ Whi p≤p.nw ∧ Tophi p≤p.nw := by
  unfold Valid at hp
  unfold Tophi Hlo Hhi Wlo Whi
  omega

theorem requested_ranks {p m lim} (hp : Valid p)
    (hl : p.mlo≤m) (hh : m≤p.mhi) (hc : lim≤p.cap) :
    Hlo p≤skip p m ∧ skip p m≤Hhi p ∧
    skip p m+min (a p m) lim≤Hhi p ∧
    Wlo p≤b p m ∧ b p m≤Whi p ∧
    min (b p m) lim≤Tophi p := by
  unfold Valid at hp
  unfold Tophi Hlo Hhi Wlo Whi skip a b
  omega

theorem total_width {p} (hp : Valid p) :
    Hhi p-Hlo p+(Whi p-Wlo p)+Tophi p≤2*(p.mhi-p.mlo)+2*p.cap := by
  unfold Valid at hp
  unfold Tophi Hlo Hhi Wlo Whi
  omega

variable {A : Type}
def rejected (g : A→Bool) (xs : List A) :=
  (xs.filter fun x=>!(g x)).length

-- Conservative full constructor charge: walk tag positions to first >L,
-- scan until R, then write every one of R-L+1 prefix records.
def buildWork (g : A→Bool) (xs : List A) (L R : Nat) :=
  rejected g xs+1 + (scan g (R-rank g xs L) (xs.drop L)).2+(R-L+1)

theorem build_work (g : A→Bool) (xs : List A) (L R : Nat)
    (hLR : L≤R) (hR : R≤(xs.filter g).length) :
    buildWork g xs L R≤2*rejected g xs+2*(R-L)+2 := by
  have hf := List.length_filter_le g xs
  have hs := window_steps g xs L R (by omega) hLR
  unfold buildWork rejected rank
  omega

theorem three_window_work (p : Pool) (hp : Valid p) (g : A→Bool)
    (white black : List A)
    (hw : (white.filter g).length=p.nh)
    (hb : (black.filter g).length=p.nw) :
    buildWork g white (Hlo p) (Hhi p)+
    buildWork g black (Wlo p) (Whi p)+
    buildWork g black 0 (Tophi p)
    ≤4*(rejected g white+rejected g black)+4*(p.mhi-p.mlo)+4*p.cap+6 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := windows_valid hp
  have a := build_work g white (Hlo p) (Hhi p) h1 (by omega)
  have b := build_work g black (Wlo p) (Whi p) h3 (by omega)
  have c := build_work g black 0 (Tophi p) (by omega) (by omega)
  have wt := total_width hp
  omega

def query (g : A→Bool) (w : A→Nat) (xs : List A) (L R i : Nat) : Nat :=
  (window g w xs L R)[i-L]?.getD 0

theorem query_exact (g : A→Bool) (w : A→Nat) (xs : List A) (L R i : Nat)
    (hLi : L≤i) (hiR : i≤R) (hR : R≤(xs.filter g).length) :
    query g w xs L R i=weight w ((xs.filter g).take i) := by
  unfold query
  rw [window_at g w xs L R i hLi hiR hR]
  rfl

theorem prepare_price (p : Pool) (hp : Valid p) (g : A→Bool) (w : A→Nat)
    (white black : List A) (hw : (white.filter g).length=p.nh)
    (hb : (black.filter g).length=p.nw) (m : Nat) (hl : p.mlo≤m) (hh : m≤p.mhi) :
    query g w white (Hlo p) (Hhi p) (skip p m)+
    query g w black (Wlo p) (Whi p) (b p m)
    =weight w ((white.filter g).take (skip p m))+
     weight w ((black.filter g).take (b p m)) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := requested_ranks (p:=p) (m:=m) (lim:=0) hp hl hh (by omega)
  obtain ⟨v1,v2,v3,v4,v5⟩ := windows_valid hp
  rw [query_exact _ _ _ _ _ _ h1 h2 (by omega),
      query_exact _ _ _ _ _ _ h4 h5 (by omega)]

-- Prefix differences give the retained item at white rank skip+j-1.
theorem white_item (p : Pool) (hp : Valid p) (g : A→Bool) (w : A→Nat)
    (white : List A) (hw : (white.filter g).length=p.nh)
    (m lim j : Nat) (hl : p.mlo≤m) (hh : m≤p.mhi) (hc : lim≤p.cap)
    (hj : 1≤j) (hJ : j≤min (a p m) lim) :
    ∃ hidx : skip p m+j-1<(white.filter g).length,
      query g w white (Hlo p) (Hhi p) (skip p m+j)-
      query g w white (Hlo p) (Hhi p) (skip p m+j-1)
      = w ((white.filter g)[skip p m+j-1]'hidx) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := requested_ranks (p:=p) (m:=m) (lim:=lim) hp hl hh hc
  obtain ⟨v1,v2,v3,v4,v5⟩ := windows_valid hp
  have hi : skip p m+j-1<(white.filter g).length := by omega
  refine ⟨hi,?_⟩
  rw [query_exact _ _ _ _ _ _ (by omega) (by omega) (by omega),
      query_exact _ _ _ _ _ _ (by omega) (by omega) (by omega)]
  have e := prefix_step w (white.filter g) (skip p m+j-1) hi
  have ar : skip p m+j-1+1=skip p m+j := by omega
  rw [ar] at e
  omega

theorem black_item (p : Pool) (hp : Valid p) (g : A→Bool) (w : A→Nat)
    (black : List A) (hb : (black.filter g).length=p.nw)
    (m lim j : Nat) (hl : p.mlo≤m) (hh : m≤p.mhi) (hc : lim≤p.cap)
    (hj : 1≤j) (hJ : j≤min (b p m) lim) :
    ∃ hidx : j-1<(black.filter g).length,
      query g w black 0 (Tophi p) j-
      query g w black 0 (Tophi p) (j-1)
      = w ((black.filter g)[j-1]'hidx) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := requested_ranks (p:=p) (m:=m) (lim:=lim) hp hl hh hc
  obtain ⟨v1,v2,v3,v4,v5⟩ := windows_valid hp
  have hi : j-1<(black.filter g).length := by omega
  refine ⟨hi,?_⟩
  rw [query_exact _ _ _ _ _ _ (by omega) (by omega) (by omega),
      query_exact _ _ _ _ _ _ (by omega) (by omega) (by omega)]
  have e := prefix_step w (black.filter g) (j-1) hi
  have ar : j-1+1=j := by omega
  rw [ar] at e
  omega

#print axioms windows_valid
#print axioms requested_ranks
#print axioms total_width
#print axioms three_window_work
#print axioms prepare_price
#print axioms white_item
#print axioms black_item
end StaticPoolBounds

