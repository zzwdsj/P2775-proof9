import SafeFinalFlow
namespace P2775Temporal.Scan.Phys

variable {n K H i : Nat} {r : Layer} {rs cs : List Layer} {L : Calls}

def StationSafe (r : Layer) (rs : List Layer) (L : Calls) :=
  PrefixOK r.side ∧ ∀ x∈L, ∀ g ≤ x.1.need.toNat, ∀ s ≤ r.canStop,
    ∀ z ≤ min x.1.a (1+s), ∀ y ≤ 1+s,
    let t := x.1
    let p : Pick := ⟨g,0,s,z,y⟩
    let av := cppAvail rs t g
    let k := t.a+t.l-z+y
    let b := t.b+own r t p-(1+(s:Int))+z
    let lo := max 0 (-av-b)
    let hi := min ((r.side.length:Int)-ds r p) (((rs.map targets).sum:Int)-k-b)
    Machine av ∧ Machine b ∧ Machine lo ∧ Machine hi ∧ k ≤ 1001 ∧
    x.2+g*(r.idx-1) ≤ 50000999 ∧
    ∀ m : Int, lo ≤ m → m ≤ hi → Index (m+ds r p) (cppPrefix r.side).length ∧
      Machine (b+m) ∧ Machine (m+1)

theorem station_safe (f : CppAt n K H i (r::rs) L) (bit : r.canStop ≤ 1) :
    StationSafe r rs L := by
  have hi := f.hi
  have tk := f.tk
  have hh := f.hh
  have a := f.frame.tasks
  have b := f.frame.free
  simp only [List.map_cons,List.sum_cons,holes] at b
  simp only [List.map_cons,List.sum_cons] at a
  have env := f.frame.env r (.head _)
  have ri := (consecutive_cons.mp f.order).1
  have ip := f.pos
  refine ⟨prefix_ok ⟨by omega,fun x h => Nat.le_trans (env.2 x h) (by omega)⟩,?_⟩
  intro x mx g hg s hs z hz y hy
  have key := f.frame.keys x mx
  simp only [KeyRange,keyOf] at key
  have need : x.1.need.toNat ≤ 1 := by cases x.1.need <;> decide
  let center := if r.realHole=true ∨ (r.idx=1 ∧ x.1.need=true) then 1 else 0
  have centerbit : r.realHole.toNat ≤ center ∧ center ≤ 1 := by
    cases e : r.realHole <;> simp [center,e] <;> split <;> omega
  have u := station_pre (a:=x.1.a) (l:=x.1.l) (b:=x.1.b) (i:=r.idx)
    (holes:=(rs.map holes).sum) (tasks:=(rs.map targets).sum) (C:=r.side.length)
    (by omega) (table_price hi f.frame.safe x mx).1
    ⟨hg,need,centerbit.1,centerbit.2,Nat.le_trans hs bit⟩ (by omega) (by omega) ⟨hz,hy⟩
  let p : Pick := ⟨g,0,s,z,y⟩
  have e : dc r p = min g r.realHole.toNat := by
    have : g=0 ∨ g=1 := by omega
    rcases this with e|e <;> cases h : r.realHole <;> simp [p,dc,e,h]
  have ownEq : own r x.1 p = center-min g r.realHole.toNat := by
    rw [← e]; rfl
  dsimp only
  rw [ownEq,ds,e,cppPrefix_len]
  simp only [cppAvail,Int.natCast_add,Int.natCast_one] at *
  obtain ⟨_,_,_,_,av,_,v,_,_,k,_,_,flow,_,_,lo,_,_,_,up,last⟩ := u
  exact ⟨av,flow,lo,up,k,v,fun m h h' =>
    ⟨(last m h h').1,(last m h h').2.2.1,(last m h h').2.1⟩⟩
#print axioms station_safe

theorem sum_bits (cs : List Layer) : cppSum cs ≤ cs.length := by
  rw [cpp_sum]
  induction cs with
  | nil => simp
  | cons r cs ih =>
    have : r.realHole.toNat ≤ 1 := by cases r.realHole <;> decide
    simp only [List.map_cons,List.sum_cons,List.length_cons]; omega
#print axioms sum_bits

def ExitSafe (i : Nat) (cs rs : List Layer) (L : Calls) :=
  (∀ k, cppSum (cs.take k) ≤ 999) ∧
  ∀ x∈L, ∀ g : Bool, Mode g x.1 cs →
    let t := x.1
    let u := cppExit i cs t g
    let T := (rs.map targets).sum
    let lim := min (cs.length:Int) ((T:Int)-u.a-u.l-max 0 u.b)
    Machine (t.b+cppSum cs) ∧ Machine (t.b+cppSum cs+cppBonus i t cs) ∧
    Machine (t.b+cppSum cs+cppBonus i t cs-g.toNat) ∧
    Machine (t.b+cppSum cs+cppBonus i t cs-g.toNat-cs.length) ∧
    Machine u.b ∧ Machine (-u.b) ∧ Machine lim ∧ Machine (max 0 (-u.b)+t.need.toNat-g.toNat)

theorem exit_safe (f : CppAt n K H i (cs++rs) L) (ne : cs≠[]) : ExitSafe i cs rs L := by
  have hi := f.hi
  have len := f.size
  rw [List.length_append] at len
  have tk := f.tk
  have hh := f.hh
  have ta := f.frame.tasks
  rw [List.map_append,sum_append] at ta
  have pos := List.length_pos_iff.mpr ne
  refine ⟨fun k => Nat.le_trans (sum_bits _) (by rw [List.length_take]; omega),?_⟩
  intro x mx g mode
  have key := f.frame.keys x mx
  simp only [KeyRange,keyOf] at key
  have need : g.toNat ≤ x.1.need.toNat ∧ x.1.need.toNat ≤ 1 := by
    cases g with
    | false => cases x.1.need <;> decide
    | true => rw [(mode rfl).1]; decide
  have bonus : cppBonus i x.1 cs ≤ 1 := by
    cases cs <;> simp [cppBonus] <;> split <;> omega
  have e := corridor_pre (a:=x.1.a) (l:=x.1.l) (b:=x.1.b) (n:=n)
    (tasks:=(rs.map targets).sum) (by omega) ⟨pos,by omega,by omega⟩
    ⟨sum_bits cs,by omega⟩ ⟨need.1,need.2,bonus⟩
  obtain ⟨_,a,b,c,d,u,v,_,_,_,lim,_,check,_⟩ := e
  simp only [cppExit] 
  refine ⟨a,b,c,d,u,v,?_,check⟩
  rw [show ((x.1.a-cs.length:Nat):Int)=max ((x.1.a:Int)-cs.length) 0 by omega]
  exact lim
#print axioms exit_safe
end P2775Temporal.Scan.Phys

