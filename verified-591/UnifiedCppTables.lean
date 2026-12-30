import UnifiedCppTrial
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys

variable {n K H i j B : Nat} {r : Layer} {cs rs : List Layer} {L : Calls}

structure ForwardTables where
  n : Nat
  D : Nat
  layer : Nat → Layer

def ForwardTables.read (a : ForwardTables) := tableLower a.n a.D a.layer
def ForwardTables.count (a : ForwardTables) (v : Layer → Nat) :=
  suffixCells a.D (fun i => v (a.layer i))

structure Located (a : ForwardTables) (n i : Nat) (rs : List Layer) : Prop where
  size : a.n=n
  index : ∀ k, k≤a.D → (a.layer k).idx=k
  stop : i+rs.length=a.D+1
  tail : tailLayers a.layer a.D i=rs

variable {a : ForwardTables}

theorem Located.next (h : Located a n i (cs++rs)) :
    Located a n (i+cs.length) rs := by
  induction cs generalizing i with
  | nil => exact h
  | cons r cs ih =>
    have len := h.stop
    simp only [List.cons_append,List.length_cons] at len
    have e := h.tail
    unfold tailLayers at e
    rw [show a.D+1-i=(a.D+1-(i+1))+1 by omega,List.range'_succ,List.map_cons,
      List.cons_append,List.cons.injEq] at e
    have t := ih (i:=i+1) ⟨h.size,h.index,by rw [List.length_append] at *; omega,e.2⟩
    rw [List.length_cons,show i+(cs.length+1)=i+1+cs.length by omega]
    exact t
#print axioms Located.next

theorem Located.at_row (h : Located a n (j+1) rs) (t : EntryState) (c : CppColumns n t) :
    j≤a.D ∧ a.read j t=lower rs t := by
  have := h.stop
  refine ⟨by omega,?_⟩
  unfold ForwardTables.read
  rw [table_lower _ _ _ h.index _ _ (h.size.symm ▸ c.1) (h.size.symm ▸ c.2),h.tail]
#print axioms Located.at_row

theorem Located.counts (h : Located a n i rs) (v : Layer → Nat) :
    a.count v i=(rs.map v).sum := by
  rw [ForwardTables.count,suffix_spec,h.tail]
#print axioms Located.counts

def atGuard (a : ForwardTables) (j B : Nat) (x : EntryState × Nat) :=
  if B<infCost then decide (x.2+a.read j x.1≤B) else true

theorem Located.guard (h : Located a n (j+1) rs) (B : Nat) (x : EntryState × Nat)
    (c : CppColumns n x.1) : atGuard a j B x=cppGuard B rs x := by
  rw [atGuard,(h.at_row x.1 c).2]; rfl
#print axioms Located.guard

-- All nested ranges use the two absolute suffix cells, including empty loops.
def stationAt (r : Layer) (T H : Nat) (cur : Calls) : Calls :=
  cur.flatMap fun (t,v) =>
    let picks := (List.range (t.need.toNat+1)).flatMap fun d =>
      let av := (H:Int)-(t.need.toNat-d:Nat)
      if av<0 then [] else
      (List.range (r.canStop+1)).flatMap fun s =>
      (List.range (min t.a (1+s)+1)).flatMap fun x =>
      ((List.range (1+s+1)).takeWhile (fun y => decide (t.a+t.l-x+y≤T))).flatMap fun y =>
        let z : Pick := ⟨d,0,s,x,y⟩
        let b0 := t.b+own r t z-(1+(s:Int))+x
        let lo := max 0 (-av-b0)
        let hi := min ((r.side.length:Int)-ds r z) ((T:Int)-(t.a+t.l-x+y:Nat)-b0)
        (List.range' lo.toNat (hi+1-lo).toNat).map fun m => Pick.mk d m s x y
    picks.map (cppStationArg r t v)

theorem Located.station (h : Located a n (j+1) rs) (r : Layer) (L : Calls) :
    stationAt r (a.count targets (j+1)) (a.count holes (j+1)) L=cppStation r rs L := by
  rw [h.counts,h.counts]; rfl
#print axioms Located.station

def yAt (i T H : Nat) (cs : List Layer) (e : CppEvent) : Calls :=
  let x := e.1
  let u := cppExit i cs x.1.1 x.2
  let lim := min (cs.length:Int) ((T:Int)-u.a-u.l-max 0 u.b)
  if max 0 (-u.b)+u.need.toNat>(H:Int) then [] else
    (List.range (lim+1).toNat).map fun y =>
      cppArgs u.a (u.a+u.l+y) u.b u.need (cppVal i cs x e.2.toNat y)

theorem y_at (i B : Nat) (cs rs : List Layer) (e : CppEvent) :
    (yAt i (rs.map targets).sum (rs.map holes).sum cs e).takeWhile (cppGuard B rs)=
      cppY i B cs rs e := by
  simp only [yAt,cppY]
  split <;> rfl
#print axioms y_at

theorem y_all (i : Nat) (cs rs : List Layer) (e : CppEvent) :
    yAt i (rs.map targets).sum (rs.map holes).sum cs e=cppY i infCost cs rs e := by
  rw [← y_at]
  generalize yAt _ _ _ _ _=xs
  induction xs with
  | nil => rfl
  | cons x l ih => rw [List.takeWhile_cons_of_pos (by simp [cppGuard]),← ih]
#print axioms y_all
end Scan
end P2775Temporal
