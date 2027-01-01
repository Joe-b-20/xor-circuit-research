import ImagePrice
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open MC.Innovations (sums)
variable {M : Mask} {I : Word} {a b c f : Gate}

def readers (F : List Gate) (B : Nat → Bool) (x : Mask) :=
  (remnant F B).filter (fun g => decide (x = g.1 ∨ x = g.2))

def blockers (F : List Gate) (B : Nat → Bool) (i : Nat) (x : Mask) :=
  distinctNew [] ((free F B).filter (fun y => decide (port F B y ∧
    y.getLsbD i = true ∧ y ^^^ x ∉ free F B)))

/-- Every reader of a killed source needs a distinct active source whose
    XOR with that source is unavailable, for each exterior bit separately. -/
theorem readerPrice (p : Minimum F) (w : Window B M) (v : x ∈ free F B)
    (mt : M.getLsbD i = false) (xt : x.getLsbD i = true) :
    (readers F B x).length ≤ (imageLoss F B (shearAt i x)).length ∧
    (imageLoss F B (shearAt i x)).length ≤ (missingImages F B (shearAt i x)).length ∧
    (missingImages F B (shearAt i x)).length ≤ (blockers F B i x).length := by
  let f := shearAt i x
  have nz : f x = 0 := by simp [f,shearAt,xt]
  have inc : readers F B x ⊆ imageLoss F B f := by
    intro g m
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    refine List.mem_filter.mpr ⟨a,?_⟩
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro u
    obtain ⟨l,r,_⟩ := of_decide_eq_true u
    rcases of_decide_eq_true b with h|h
    · exact l (h ▸ nz)
    exact r (h ▸ nz)
  have n : (readers F B x).Nodup := ((gatesND (MinimumValid p).fr).filter _).filter _
  refine ⟨subLen n inc,imagePrice p (fun _ _ => shearAdd _ _ _ _)
    (fun y t => shearFixed mt (w.outputs _ t) x) ?_,?_⟩
  · intro y a h
    by_cases z : y.getLsbD i = true
    · exact ⟨y,a.1,x,v,by simp [shearAt,z]⟩
    exact False.elim (h (by simpa [shearAt,z] using a.1))
  have inc' : missingImages F B f ⊆ (blockers F B i x).map f := by
    intro z m
    obtain ⟨m',d⟩ := ((newSpec _ _).2.1 _).mp m
    obtain ⟨y,a,rfl⟩ := List.mem_map.mp m'
    obtain ⟨b,c⟩ := List.mem_filter.mp a
    have h : y.getLsbD i = true := by
      apply Classical.byContradiction;intro q
      exact d (by simpa [f,shearAt,q] using b)
    have o : y ^^^ x ∉ free F B := by simpa [f,shearAt,h] using d
    exact List.mem_map_of_mem (((newSpec _ _).2.1 _).mpr ⟨List.mem_filter.mpr
      ⟨b,decide_eq_true ⟨of_decide_eq_true c,h,o⟩⟩,by simp⟩)
  have nd : (missingImages F B f).Nodup := (newSpec _ _).1
  have c := subLen nd inc'
  rw [List.length_map] at c
  exact c

end Spill
#print axioms Spill.readerPrice
end
end MC.Cut.Strip.Fold.Triad.Core
