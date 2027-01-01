import RearVolume
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

variable {T : RootedTree} {s h : Nat} {A H : Holes} {P : List ParkEntry}

theorem rear_width {R : List Wire} {a l : List Supply} {c : List Nat}
    (ax : Axis T y s h) (vh : ValidHoles T.cutTree H)
    (plan : RearPlan T y h P H R a l c) :
    a.length+l.length≤(rearPoints T s H).length+c.length := by
  let tag := fun x => (decide (level T y x=0),x)
  let D := R.map Prod.snd ++ c
  have sub : R.map Prod.fst ++ (a++l) ⊆ (rearPoints T s H).map tag ++ D.map (Prod.mk true) := by
    intro b mb
    have stock : RearStock T y h P H b := by
      rcases List.mem_append.mp mb with m|m
      · obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
        obtain ⟨lo,send⟩ := plan.pair _ me
        refine ⟨lo,?_⟩
        unfold CanSend at send
        split at send
        · rename_i eq
          rw [if_pos eq]
          refine send.1.imp_right ?_
          intro task
          rcases List.mem_append.mp task with center|park
          · obtain ⟨i,hi,ic,ex⟩ := mainRange_mem.mp center
            have eqi := spine_project (ascent_spine ax.vy) (i:=i)
            have cap : i≤T.dep y := by omega
            rw [ex,show level T y (ascent T y i)=i from eqi cap] at lo
            exact .inl ⟨i,hi,lo,ex⟩
          · exact .inr park
        · rename_i eq; rw [if_neg eq]; exact send
      · rcases List.mem_append.mp m with m|m
        · exact (plan.ready _ m).1
        · exact (plan.locked _ m).1
    obtain ⟨lo,g⟩ := stock
    have init (free : H b.2=true) (e : tag b.2=b) :
        b∈(rearPoints T s H).map tag ++ D.map (Prod.mk true) :=
      List.mem_append_left _ (List.mem_map.mpr ⟨b.2,List.mem_filter.mpr
        ⟨vh _ free,(Bool.and_eq_true _ _).mpr ⟨free,ax.is_back lo⟩⟩,e⟩)
    split at g
    · rename_i e
      rcases g with ⟨free,z⟩|task
      · exact init free (by simp [tag,show level T y b.2=0 by omega,← e])
      · exact List.mem_append_right _ (List.mem_map.mpr
          ⟨b.2,(plan.tasks.2 _).mpr task,by rw [← e]⟩)
    · rename_i e
      exact init g.1 (by simp [tag,Nat.ne_of_gt g.2,← show b.1=false by simpa using e])
  have := distinct_length plan.distinct sub
  simp only [D,List.length_append,List.length_map] at this
  omega
#print axioms rear_width

theorem offer_width (off : ArithmeticOffer T s A t n)
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    t.a+t.l≤(rearPoints T s A).length+2 ∧ t.b≤0 ∧ left t≤2 ∧ cut t≤n := by
  obtain ⟨d,y,h,H,p,P,c,r,e,pk,low,cap,neg,⟨q,W,i,m,na,nl,nc,_⟩,bill⟩ :=
    off.real vs ns va ha
  obtain ⟨ax,vh,span⟩ := e.axis vs ns va ha
  have le := rear_width ax vh (m.build ax pk vh span low t.a t.l)
  rw [na,nl,nc,← entry_volume e vs ns ha] at le
  unfold left cut
  omega
#print axioms offer_width

end Scan
end P2775Temporal
