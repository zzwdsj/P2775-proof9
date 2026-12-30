import SafeFinalStorage
import SafeFinalFrames
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local

def TerminalOK (r : Layer) (t : EntryState) (v : Nat) :=
  let z := lastPick t 0
  let u := lastM r t
  let k := u.toNat+ds r z
  let p := (cppPrefix r.side)[k]?.getD 0
  fits32 (1-(t.a:Int)) ∧ fits32 (1-(t.a:Int)-t.b) ∧ fits32 u ∧ fits32 (u+ds r z) ∧
  (0≤u → u+ds r z≤(r.side.length:Int) →
    k≤r.side.length ∧ (cppPrefix r.side)[k]?=some p ∧
    fits32 ((v:Int)+p) ∧ fits32 ((t.need.toNat:Int)*(r.idx-1:Nat)) ∧
    (v:Int)+p+(t.need.toNat:Int)*(r.idx-1:Nat)<1000000000)

def RunSafe (a : ForwardTables) (n K H i : Nat) (p : Trials) {rs : List Layer}
    (q : LoopPlan rs) (L : Calls) (B : Nat) : Prop :=
  if L.isEmpty then True else
  match q with
  | .last (r:=r) _ => ∀ x∈L, TerminalOK r x.1 x.2
  | .station (r:=r) (rs:=tail) _ _ t =>
    let raw := cppStation r tail L
    let saved := cppSaved B tail raw
    StationSafe r tail L ∧ Guarded a i tail raw ∧ Written n K H saved ∧
    (∀ k, PrefixStore a K H i B tail (raw.take k)) ∧
    RunSafe a n K H (i+1) p t (switchRow saved) B
  | .chain (cs:=cs) (rs:=tail) _ _ _ t =>
    let j := i+cs.length-1
    let raw := cppCorridor i n B cs tail L
    let saved := cppSaved B tail raw
    let cur := switchRow saved
    let C := cppLimit i n p cs tail cur B
    ExitSafe i cs tail L ∧ (∀ e∈(cppBatch i n cs L).1, CacheSafe n i cs e) ∧
    Guarded a j tail (cppCorridor i n infCost cs tail L) ∧ Written n K H saved ∧
    (∀ k, PrefixStore a K H j B tail (raw.take k)) ∧
    (∀ x∈cur, ScoreOK tail x ∧ ∀ c∈operands j x.1, LBCell.valid a c) ∧
    (if C<B then RunSafe a n K H (i+cs.length) (updateTrials p B C) t (cppTrim tail C cur) C
     else RunSafe a n K H (i+cs.length) p t cur B)

theorem run_safe {a : ForwardTables} {n K H i B : Nat} {rs : List Layer} {L : Calls}
    (q : LoopPlan rs) (f : CppAt n K H i rs L) (u : Located a n i rs)
    (bud : B≤infCost) (p : Trials) : RunSafe a n K H i p q L B := by
  induction q generalizing i L B p with
  | @last r h =>
    rw [RunSafe]
    split
    · trivial
    exact fun x m => terminal_safe f x.1 x.2 m
  | @station r tail g bit q ih =>
    rw [RunSafe]
    split
    · trivial
    have v := Located.next (cs:=[r]) (rs:=tail) u
    refine ⟨station_safe f bit,guarded (cs:=[r]) (rs:=tail) f v (f.station_tested g bit),
      written f.hi (f.station_cert g bit bud),fun k => prefix_store (written f.hi (f.station_cert g bit bud)) k (fun init => f.station_history u g bit init B k),?_⟩
    obtain ⟨eq,next⟩ := f.station g bit bud
    rw [eq]; exact ih next v bud p
  | @chain cs tail ne pl edge q ih =>
    rw [RunSafe]
    split
    · trivial
    have v : Located a n (i+cs.length-1+1) tail := by
      have := f.pos
      rw [show i+cs.length-1+1=i+cs.length by omega]
      exact u.next
    refine ⟨exit_safe f ne,cache_safe_event f ne,guarded f v (f.chain_tested ne pl),
      written f.hi (f.chain_cert ne pl bud),fun k => prefix_store (written f.hi (f.chain_cert ne pl bud)) k (fun init => f.chain_history u ne pl init B k),?_,?_⟩
    · intro x m
      obtain ⟨c,s⟩ := after_chain f ne pl edge bud x m
      exact ⟨s,(v.operands_ok c).1⟩
    · obtain ⟨eq,next,_⟩ := f.chain ne pl bud
      rw [eq]
      split
      · rename_i lt
        rw [cpp_trim]
        exact ih (next.reduce _) u.next (Nat.le_trans (Nat.le_of_lt lt) bud) _
      · exact ih next u.next bud p
#print axioms run_safe
end P2775Temporal.Scan.Phys


