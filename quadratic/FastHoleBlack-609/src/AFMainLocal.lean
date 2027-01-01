import AFMain
namespace AFMainLocal
open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)
open AFPrice AFPricePhysical AFMain
abbrev Label:=P2775Temporal.AFBridge.Label
abbrev Station:=P2775Temporal.AFBridge.Station
abbrev out:=P2775Temporal.AFBridge.out
abbrev cut:=P2775Temporal.AFBridge.cut

theorem raw_valid {t u:State} {xs:List Raw} {c:Int} (h:RawTrace t xs u c) (hv:Valid t):Valid u:=by
  induction h with
  | nil=>exact hv
  | cons h _ ih=>exact ih (out_valid h)

theorem real_entry_valid {T:RootedTree} {s:Nat} {A:Holes} {pre:List Layer} {e:Entry}
    (h:RealEntry T s A pre e):Valid e.state:=by
  obtain ⟨t,p,qs,c,ho,hm,hg,hcost⟩:=h
  exact raw_valid hg (norm_valid _)

def asLabel (e:Entry):Label:=⟨e.state,e.cost⟩
def asEntry (l:Label):Entry:=⟨l.v,l.c⟩
theorem as_entry_label (e:Entry):asEntry (asLabel e)=e:=by cases e;rfl
theorem as_label_entry (l:Label):asLabel (asEntry l)=l:=by cases l;rfl

def directory (xs:List Entry):List Entry:=(compress (xs.map asLabel)).map asEntry
theorem directory_in {e:Entry} {xs:List Entry} (he:e∈directory xs):e∈xs:=by
  obtain ⟨l,hl,rfl⟩:=List.mem_map.mp he
  obtain ⟨z,hz,rfl⟩:=List.mem_map.mp (compress_sound hl)
  simpa [as_entry_label] using hz

theorem dir_real {T:RootedTree} {s:Nat} {A:Holes} {pre:List Layer} {xs:List Entry}
    (h:∀ e∈xs,RealEntry T s A pre e):∀ e∈directory xs,RealEntry T s A pre e:=
  fun e he=>h e (directory_in he)

def LocalBudget (xs:List Entry) (post:List Layer) (B:Int):Prop:=
  ∃ e∈xs,∃ c,Run e.state post c∧e.cost+c≤B

theorem label_budget_iff {xs:List Entry} {post:List Layer} {B:Int}
    (h:∀ e∈xs,Valid e.state):LocalBudget xs post B↔ListBudget (xs.map asLabel) post B:=by
  constructor
  · rintro ⟨e,he,c,hr,hc⟩
    have he0:=h e he
    obtain ⟨d,hd,g⟩:=greedy_complete hr he0 (by simp [Dom] : Dom e.state e.state)
    refine ⟨asLabel e,List.mem_map.mpr ⟨e,he,rfl⟩,d,g,?_⟩
    change e.cost+d≤B;omega
  · rintro ⟨l,hl,c,hg,hc⟩
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp hl
    exact ⟨e,he,c,greedy_sound hg,hc⟩

theorem directory_station_cover {xs:List Entry} {r:Layer} {post:List Layer} {B:Int}
    (hv:∀ e∈xs,Valid e.state) (hs:Station r) (h:LocalBudget xs (r::post) B):
    LocalBudget (directory xs) (r::post) B:=by
  have hvalid:∀ l∈xs.map asLabel,Valid l.v:=by
    intro l hl
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp hl
    exact hv e he
  have g:ListBudget (compress (xs.map asLabel)) (r::post) B:=
    (compress_station_iff hvalid hs B).mpr ((label_budget_iff hv).mp h)
  obtain ⟨l,hl,c,hg,hc⟩:=g
  exact ⟨asEntry l,List.mem_map.mpr ⟨l,hl,rfl⟩,c,greedy_sound hg,hc⟩

theorem directory_terminal_cover {xs:List Entry} {r:Layer} {B:Int}
    (hv:∀ e∈xs,Valid e.state) (hs:r.terminal=true) (h:LocalBudget xs [r] B):
    LocalBudget (directory xs) [r] B:=by
  have hvalid:∀ l∈xs.map asLabel,Valid l.v:=by
    intro l hl
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp hl
    exact hv e he
  have g:ListBudget (compress (xs.map asLabel)) [r] B:=
    (compress_terminal_iff hvalid hs B).mpr ((label_budget_iff hv).mp h)
  obtain ⟨l,hl,c,hg,hc⟩:=g
  exact ⟨asEntry l,List.mem_map.mpr ⟨l,hl,rfl⟩,c,greedy_sound hg,hc⟩

-- Actual trim at AF.cpp 623-636: one minimum (cost,b) among l=0
-- labels with the same net. A removed label is always dominated by a
-- surviving such minimum: strict cost decrease, smaller debt, zero lock.
def BestZero (xs:List Entry) (e:Entry) (w:Entry):Prop :=
  w∈xs∧w.state.l=0∧net w.state=net e.state∧
  ∀ z∈xs,z.state.l=0→net z.state=net e.state→
      w.cost≤z.cost∧(w.cost=z.cost→w.state.b≤z.state.b)

def TrimSpec (xs ys:List Entry):Prop :=
  (∀ e∈ys,e∈xs) ∧
  (∀ e∈xs, e∈ys ∨ ∃ w,BestZero xs e w∧w.cost<e.cost∧w.state.b≤e.state.b) ∧
  (∀ e w,BestZero xs e w→w∈ys)

theorem trim_cover {xs ys:List Entry} {post:List Layer} {B:Int}
    (hv:∀ e∈xs,Valid e.state) (htrim:TrimSpec xs ys) (g:LocalBudget xs post B):
    LocalBudget ys post B:=by
  obtain ⟨e,he,c,hc,hcost⟩:=g
  rcases htrim.2.1 e he with keep|drop
  · exact ⟨e,keep,c,hc,hcost⟩
  · obtain ⟨w,hbest,hfee,hdebt⟩:=drop
    have hva:=hv _ hbest.1
    have hve:=hv _ he
    have dom:Dom w.state e.state:=⟨hdebt,by rw [hbest.2.1];exact hve.2.1,hbest.2.2.1⟩
    obtain ⟨d,hd,hr⟩:=greedy_complete hc hva dom
    exact ⟨w,htrim.2.2 _ _ hbest,d,greedy_sound hr,by omega⟩

-- Exact one-step actual transition append. No return label is purely virtual.
theorem append_real_step {T:RootedTree} {s:Nat} {A:Holes} {pre:List Layer} {e:Entry}
    (he:RealEntry T s A pre e) {r:Layer} {p:Pick} {x:Int} (h:LegalAF r e.state p x):
    RealEntry T s A (pre++[r]) ⟨out r e.state p x,e.cost+fee r p x+cut (out r e.state p x)⟩:=by
  obtain ⟨t,b,qs,c,ho,hm,hr,hcost⟩:=he
  let q:Raw:=⟨r,p,x⟩
  have one:RawTrace e.state [q] (out r e.state p x) (fee r p x+cut (out r e.state p x)):=by
    have hh:=RawTrace.cons (q:=q) h (RawTrace.nil (out r e.state p x))
    simpa [q,AFSelection.Actual.out,AFSelection.Actual.cut] using hh
  have tr:=AFShort.rawTrace_append hr one
  refine ⟨t,b,qs++[q],c+(fee r p x+cut (out r e.state p x)),ho,by simp [hm,q],tr,?_⟩
  change e.cost+(fee r p x:Int)+cut (out r e.state p x)=(b:Int)+(c+(fee r p x+cut (out r e.state p x)))
  omega

#print axioms real_entry_valid
#print axioms directory_station_cover
#print axioms directory_terminal_cover
#print axioms trim_cover
#print axioms append_real_step

-- A finite best-zero scan, matching best[net] lexicographic (cost,debt).
def lexLE (u v:Entry):Prop := u.cost≤v.cost ∧ (u.cost=v.cost→u.state.b≤v.state.b)
theorem lex_refl (u:Entry):lexLE u u:=by unfold lexLE;omega
theorem lex_trans {u v w:Entry} (h:lexLE u v) (g:lexLE v w):lexLE u w:=by
  unfold lexLE at *;omega
theorem lex_total (u v:Entry):lexLE u v∨lexLE v u:=by unfold lexLE;omega

def minZero (e:Entry):List Entry→Option Entry
  | []=>none
  | x::xs=>
    let old:=minZero e xs
    if x.state.l=0 ∧ net x.state=net e.state then
      match old with
      | none=>some x
      | some y=>if x.cost<y.cost ∨ (x.cost=y.cost∧x.state.b≤y.state.b) then some x else some y
    else old

def ZeroSpec (e:Entry) (xs:List Entry):Option Entry→Prop
  | none=>∀ w∈xs,¬(w.state.l=0∧net w.state=net e.state)
  | some w=>BestZero xs e w

theorem minZero_ok (e:Entry) (xs:List Entry):ZeroSpec e xs (minZero e xs):=by
  induction xs with
  | nil=>simp [minZero,ZeroSpec]
  | cons x xs ih=>
    unfold minZero
    split
    next hx =>
      cases h:minZero e xs with
      | none=>
        rw [h] at ih
        refine ⟨by simp,hx.1,hx.2,?_⟩
        intro z hz hz0 hznet
        rcases List.mem_cons.mp hz with rfl|mem
        · exact lex_refl _
        · exact False.elim (ih z mem ⟨hz0,hznet⟩)
      | some y=>
        rw [h] at ih
        change BestZero xs e y at ih
        change ZeroSpec e (x::xs) (if x.cost<y.cost ∨ (x.cost=y.cost∧x.state.b≤y.state.b) then some x else some y)
        split
        next hxy =>
          have lexy:lexLE x y:=by unfold lexLE;omega
          refine ⟨by simp,hx.1,hx.2,?_⟩
          intro z hz hz0 hznet
          rcases List.mem_cons.mp hz with rfl|mem
          · exact lex_refl _
          · exact lex_trans lexy (ih.2.2.2 z mem hz0 hznet)
        next hxy=>
          have leyx:lexLE y x:=by unfold lexLE;omega
          refine ⟨by simp [ih.1],ih.2.1,ih.2.2.1,?_⟩
          intro z hz hz0 hznet
          rcases List.mem_cons.mp hz with rfl|mem
          · exact leyx
          · exact ih.2.2.2 z mem hz0 hznet
    next hx=>
      cases h:minZero e xs with
      | none=>
        rw [h] at ih
        intro z hz hzgood
        rcases List.mem_cons.mp hz with rfl|mem
        · exact hx hzgood
        · exact ih z mem hzgood
      | some y=>
        rw [h] at ih
        change BestZero xs e y at ih
        refine ⟨by simp [ih.1],ih.2.1,ih.2.2.1,?_⟩
        intro z hz hz0 hznet
        rcases List.mem_cons.mp hz with rfl|mem
        · exact False.elim (hx ⟨hz0,hznet⟩)
        · exact ih.2.2.2 z mem hz0 hznet

def keepTrim (xs:List Entry) (e:Entry):Bool:=
  match minZero e xs with
  | none=>true
  | some w=>decide (e.cost≤w.cost ∨ e.state.b<w.state.b)

def trim (xs:List Entry):List Entry:=xs.filter (keepTrim xs)

theorem trim_spec (xs:List Entry):TrimSpec xs (trim xs):=by
  refine ⟨fun e he=>(List.mem_filter.mp he).1,?_,?_⟩
  · intro e he
    by_cases keep:keepTrim xs e=true
    · exact .inl (List.mem_filter.mpr ⟨he,keep⟩)
    · cases h:minZero e xs with
      | none=>simp [keepTrim,h] at keep
      | some w=>
        have best:=minZero_ok e xs
        rw [h] at best
        have bb:BestZero xs e w:=best
        simp [keepTrim,h] at keep
        exact .inr ⟨w,bb,by omega,by omega⟩
  · intro e w best
    refine List.mem_filter.mpr ⟨best.1,?_⟩
    cases h:minZero w xs with
    | none=>simp [keepTrim,h]
    | some v=>
      have hv:=minZero_ok w xs
      rw [h] at hv
      change BestZero xs w v at hv
      have same:net v.state=net e.state:=hv.2.2.1.trans best.2.2.1
      have le: w.cost≤v.cost:=(best.2.2.2 v hv.1 hv.2.1 same).1
      simp [keepTrim,h,le]

theorem actual_trim_cover {xs:List Entry} {post:List Layer} {B:Int}
    (hv:∀ e∈xs,Valid e.state) (g:LocalBudget xs post B):
    LocalBudget (trim xs) post B:=trim_cover hv (trim_spec xs) g

#print axioms minZero_ok
#print axioms trim_spec
#print axioms actual_trim_cover

def normalize (i:Nat) (xs:List Entry):List Entry := if i=0 then xs else trim (directory xs)

theorem normalize_real {T:RootedTree} {s:Nat} {A:Holes} {C:Cuts} {i:Nat}
    {xs:List Entry} (h:∀ e∈xs,Real T s A C (i,e)):
    ∀ e∈normalize i xs,Real T s A C (i,e):=by
  intro e he
  unfold normalize at he
  split at he
  · exact h e he
  · exact h e (directory_in (List.mem_filter.mp he).1)

theorem normalize_cover {T:RootedTree} {s B:Nat} {A:Holes} {C:Cuts} {i:Nat}
    {xs:List Entry} (h:∀ e∈xs,Real T s A C (i,e))
    (hcut:i=0∨(∃ r rs,C.post i=r::rs∧Station r)∨(∃ r,C.post i=[r]∧r.terminal=true))
    (g:∃ e∈xs,Good T s A C B (i,e)):
    ∃ e∈normalize i xs,Good T s A C B (i,e):=by
  by_cases hi:i=0
  · simpa [normalize,hi] using g
  have hvalid:∀ e∈xs,Valid e.state:=fun e he=>real_entry_valid (h e he).2
  have old: LocalBudget xs (C.post i) ((B:Int)-T.dep s):=by
    obtain ⟨e,he,_,d,hr,hb⟩:=g
    change e.cost+d+T.dep s≤B at hb
    exact ⟨e,he,d,hr,by omega⟩
  have hd:LocalBudget (directory xs) (C.post i) ((B:Int)-T.dep s):=by
    rcases hcut.resolve_left hi with ⟨r,rs,eq,hs⟩|⟨r,eq,hs⟩
    · rw [eq] at old ⊢
      exact directory_station_cover hvalid hs old
    · rw [eq] at old ⊢
      exact directory_terminal_cover hvalid hs old
  have htr:=actual_trim_cover (fun e he=>hvalid e (directory_in he)) hd
  obtain ⟨e,he,d,hr,hb⟩:=htr
  have hmem:e∈normalize i xs:=by simp [normalize,hi];exact he
  refine ⟨e,hmem,normalize_real h e hmem,d,hr,?_⟩
  change e.cost+d+T.dep s≤B
  omega

#print axioms normalize_real
#print axioms normalize_cover
end AFMainLocal
