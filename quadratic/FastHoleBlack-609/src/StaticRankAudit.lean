import Std
import Std.Tactic

namespace StaticRankAudit
variable {A : Type}

-- Stop when the remaining required accepted ranks reach zero.
def scan (good : A → Bool) (need : Nat) (xs : List A) : List A × Nat :=
  match need, xs with
  | 0, _ => ([],0)
  | _, [] => ([],0)
  | k+1, x::rest =>
      if good x then
        let p := scan good k rest
        (x::p.1,p.2+1)
      else
        let p := scan good (k+1) rest
        (p.1,p.2+1)

theorem scan_value (good : A→Bool) (need : Nat) (xs : List A) :
    (scan good need xs).1=(xs.filter good).take need := by
  induction xs generalizing need with
  | nil => cases need <;> rfl
  | cons x xs ih =>
    cases need with
    | zero => rfl
    | succ k =>
      by_cases h : good x=true
      · simp [scan,List.filter_cons,h,ih]
      · have hf : good x=false := Bool.eq_false_iff.mpr h
        simp [scan,List.filter_cons,hf,ih]

theorem scan_steps (good : A→Bool) (need : Nat) (xs : List A) :
    (scan good need xs).2≤need+(xs.filter fun x=>!(good x)).length := by
  induction xs generalizing need with
  | nil => cases need <;> simp [scan]
  | cons x xs ih =>
    cases need with
    | zero => simp [scan]
    | succ k =>
      by_cases h : good x=true
      · have b := ih k
        simp [scan,List.filter_cons,h]
        omega
      · have hf : good x=false := Bool.eq_false_iff.mpr h
        have b := ih (k+1)
        simp [scan,List.filter_cons,hf]
        omega

theorem split_count (good : A→Bool) (xs : List A) :
    (xs.filter good).length + (xs.filter fun x=>!(good x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : good x <;> simp [List.filter_cons,h] <;> omega

-- The cached global L-prefix is restricted by deleting excluded ranks.
-- Starting at r accepted values, the actual sequential work to true rank R
-- is R-L plus at most all excluded elements in the original column.
theorem window_steps (good : A→Bool) (xs : List A) (L R : Nat)
    (hL : L≤xs.length) (_hLR : L≤R) :
    (scan good (R-((xs.take L).filter good).length) (xs.drop L)).2
      ≤ R-L+(xs.filter fun x=>!(good x)).length := by
  have c := split_count good (xs.take L)
  rw [List.length_take, Nat.min_eq_left hL] at c
  have s := scan_steps good (R-((xs.take L).filter good).length) (xs.drop L)
  have h := congrArg (fun ys : List A => (ys.filter fun x=>!(good x)).length)
    (List.take_append_drop L xs)
  simp only [List.filter_append,List.length_append] at h
  omega

def weight (w : A→Nat) : List A→Nat
  | [] => 0
  | x::xs => w x + weight w xs

theorem weight_append (w : A→Nat) (x y : List A) :
    weight w (x++y)=weight w x+weight w y := by
  induction x with
  | nil => simp [weight]
  | cons a x ih => simp [weight,ih]; omega

theorem split_weight (good : A→Bool) (w : A→Nat) (xs : List A) :
    weight w (xs.filter good) + weight w (xs.filter fun x=>!(good x)) = weight w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : good x <;> simp [List.filter_cons,weight,h] <;> omega

-- The prefix global sum can be corrected by summing exactly the excluded ranks.
def cached (good : A→Bool) (w : A→Nat) (xs : List A) (L : Nat) :=
  weight w (xs.take L)-weight w ((xs.take L).filter fun x=>!(good x))

theorem cached_value (good : A→Bool) (w : A→Nat) (xs : List A) (L : Nat) :
    cached good w xs L=weight w ((xs.take L).filter good) := by
  have h := split_weight good w (xs.take L)
  unfold cached
  omega

theorem prefix_join (good : A→Bool) (xs : List A) (L R : Nat) (h : L≤R) :
    (xs.take L).filter good ++ ((xs.drop L).filter good).take (R-((xs.take L).filter good).length)
      = (xs.filter good).take R := by
  have hLen := List.length_filter_le good (xs.take L)
  have hTake : (xs.take L).length≤L := by rw [List.length_take]; exact Nat.min_le_left _ _
  have rle : ((xs.take L).filter good).length≤R := by omega
  have eq := congrArg (fun ys : List A => ys.filter good) (List.take_append_drop L xs)
  simp only [List.filter_append] at eq
  rw [←eq]
  have arg : R=((xs.take L).filter good).length+(R-((xs.take L).filter good).length) := by omega
  have eqTake := @List.take_append A ((xs.take L).filter good) ((xs.drop L).filter good) (R-((xs.take L).filter good).length)
  rw [←arg] at eqTake
  exact eqTake.symm

def windowValue (good : A→Bool) (w : A→Nat) (xs : List A) (L R : Nat) :=
  cached good w xs L + weight w (scan good (R-((xs.take L).filter good).length) (xs.drop L)).1

theorem window_value (good : A→Bool) (w : A→Nat) (xs : List A) (L R : Nat)
    (h : L≤R) : windowValue good w xs L R=weight w ((xs.filter good).take R) := by
  unfold windowValue
  rw [cached_value,scan_value,←weight_append,prefix_join good xs L R h]

-- Per-arm sorted rank occurrence table with source payloads.
def tags (bad : A→Bool) (start : Nat) : List A→List (Nat×A)
  | [] => []
  | x::xs => if bad x then (start,x)::tags bad (start+1) xs
             else tags bad (start+1) xs

theorem tags_payload (bad : A→Bool) (start : Nat) (xs : List A) :
    (tags bad start xs).map Prod.snd = xs.filter bad := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih => cases h : bad x <;> simp [tags,List.filter_cons,h,ih]

theorem tags_lower (bad : A→Bool) (start : Nat) (xs : List A) :
    ∀ t∈tags bad start xs, start≤t.1 := by
  induction xs generalizing start with
  | nil => simp [tags]
  | cons x xs ih =>
    unfold tags
    split
    · intro t ht
      rcases List.mem_cons.mp ht with e | h
      · subst t; omega
      · have q := ih (start+1) t h
        omega
    · intro t ht
      have q := ih (start+1) t ht
      omega

theorem tags_prefix (bad : A→Bool) (start L : Nat) (xs : List A) :
    (tags bad start xs).takeWhile (fun z=>z.1<L) =
      tags bad start (xs.take (L-start)) := by
  induction xs generalizing start with
  | nil => simp [tags]
  | cons x xs ih =>
    by_cases h : start<L
    · have ar : L-start=(L-(start+1))+1 := by omega
      cases hb : bad x <;>
        simp [tags,hb,h,ar,ih]
    · have ar : L-start=0 := by omega
      have ar2 : L-(start+1)=0 := by omega
      cases hb : bad x <;>
        simp [tags,hb,h,ar,ar2,ih]

theorem occurrence_prefix (bad : A→Bool) (xs : List A) (L : Nat) :
    ((tags bad 0 xs).takeWhile (fun z=>z.1<L)).map Prod.snd=(xs.take L).filter bad := by
  rw [tags_prefix]
  simp [tags_payload]

#print axioms cached_value
#print axioms prefix_join
#print axioms window_value
#print axioms tags_prefix
#print axioms occurrence_prefix
#print axioms scan_value
#print axioms scan_steps
#print axioms split_count
#print axioms window_steps
end StaticRankAudit

