import TeachingEntryBridge
namespace TeachingCorridor
open TeachingPrice
abbrev Bit:=Bool×Bool -- black at destination, choose departed centre release

def count : List Bit→Nat
  | []=>0
  | (_,y)::rs=>y.toNat+count rs

def maskCost : List Bit→Int
  | []=>0
  | (_,true)::rs=>(rs.length:Int)+1+maskCost rs
  | (_,false)::rs=>maskCost rs

def walkMask (v:Row) : List Bit→Row
  | []=>v
  | (b,y)::rs=>walkMask (whiteStep (shift v y.toNat 0) b) rs

theorem count_le_len (rs:List Bit):count rs≤rs.length:=by
  induction rs with
  | nil=>simp [count]
  | cons x rs ih=>obtain ⟨b,y⟩:=x;cases y <;> simp [count] <;> omega

theorem mask_exact (v:Row) (rs:List Bit):
    walkMask v rs=shift (walk v (rs.map Prod.fst)) (count rs) (maskCost rs):=by
  induction rs generalizing v with
  | nil => cases v;simp [walkMask,walk,count,maskCost,shift]
  | cons x rs ih =>
    obtain ⟨b,y⟩:=x
    cases y
    · simp only [walkMask,walk,List.map_cons,count,maskCost,Bool.toNat_false,Int.natCast_zero,Nat.zero_add]
      have h:shift v 0 0=v:=by cases v;simp [shift]
      rw [h,ih]
    · simp only [walkMask,walk,List.map_cons,count,maskCost,Bool.toNat_true,Int.natCast_one,Int.natCast_add]
      rw [ih,step_shift,walk_shift,shift_assoc]
      simp
      congr 1 <;> omega

theorem mask_lower (rs:List Bit):tri (count rs:Int)≤maskCost rs:=by
  induction rs with
  | nil=>decide
  | cons x rs ih=>
    obtain ⟨b,y⟩:=x
    cases y
    · simpa [count,maskCost] using ih
    · have e:=tri_diff (count rs:Int)
      have c:=count_le_len rs
      simp only [count,maskCost,Bool.toNat_true,Int.natCast_add,Int.natCast_one]
      rw [Int.add_comm 1,e]
      omega

def suffixMask : List Bool→Nat→List Bit
  | [],_=>[]
  | b::rs,h=>
    if h>rs.length then (b,true)::suffixMask rs (h-1)
    else (b,false)::suffixMask rs h

theorem suffix_black (rs:List Bool) (h:Nat):(suffixMask rs h).map Prod.fst=rs:=by
  induction rs generalizing h with
  | nil=>rfl
  | cons b rs ih=>unfold suffixMask;split <;> simp [ih]

theorem suffix_cost (rs:List Bool) (h:Nat) (cap:h≤rs.length):
    count (suffixMask rs h)=h ∧ maskCost (suffixMask rs h)=tri (h:Int):=by
  induction rs generalizing h with
  | nil=>
    have z:h=0:=by simpa using cap
    subst h
    decide
  | cons b rs ih=>
    rw [suffixMask]
    by_cases big:h>rs.length
    · rw [if_pos big]
      have eq:h=rs.length+1:=by simp at cap;omega
      have e:=ih (h-1) (by omega)
      have hc:(suffixMask rs (h-1)).length=rs.length:=by
        have t:=congrArg List.length (suffix_black rs (h-1))
        simpa using t
      simp only [count,maskCost,Bool.toNat_true]
      rw [e.1,e.2,hc]
      have t:=tri_diff (↑(h-1:Nat):Int)
      have u:(↑(h-1:Nat):Int)+1=h:=by omega
      rw [u] at t
      constructor <;> omega
    · rw [if_neg big]
      simpa [count,maskCost] using ih h (by omega)

theorem suffix_exact (v:Row) (rs:List Bool) (h:Nat) (cap:h≤rs.length):
    walkMask v (suffixMask rs h)=corridor v rs h:=by
  rw [mask_exact,suffix_black]
  obtain ⟨a,b⟩:=suffix_cost rs h cap
  simp [a,b,corridor,release]

theorem cheapest_given_count (v:Row) (rs:List Bit):
    let w:=corridor v (rs.map Prod.fst) (count rs)
    w.x=(walkMask v rs).x∧w.l=(walkMask v rs).l∧w.b=(walkMask v rs).b∧
    w.c≤(walkMask v rs).c:=by
  dsimp only
  rw [mask_exact]
  simp [corridor,release,shift]
  exact mask_lower rs

theorem mask_full_count (rs:List Bit) (all:∀ e∈rs,e.2=true):count rs=rs.length:=by
  induction rs with
  | nil=>rfl
  | cons x rs ih=>
    have h:=all x (by simp)
    obtain ⟨b,y⟩:=x
    change y=true at h
    subst y
    simp [count,ih (fun e em=>all e (by simp [em]))]
    omega

theorem full_mask_cheapest (v:Row) (rs:List Bit) (all:∀ e∈rs,e.2=true):
    let w:=corridor v (rs.map Prod.fst) rs.length
    w.x=(walkMask v rs).x∧w.l=(walkMask v rs).l∧w.b=(walkMask v rs).b∧w.c≤(walkMask v rs).c:=by
  have h:=cheapest_given_count v rs
  rw [mask_full_count rs all] at h
  exact h

#print axioms mask_exact
#print axioms mask_lower
#print axioms suffix_cost
#print axioms suffix_exact
#print axioms cheapest_given_count
#print axioms full_mask_cheapest
end TeachingCorridor
