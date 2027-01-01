import MergeAll

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes TwoHoles
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable {F : List Gate} {T W : List (Nib × Mask)} {U : List Nib}

/-- A balanced family of requests at the roots contributes nothing on
the eight input coordinates if the representatives have distinct keys. -/
def stable (F : List Gate) := ∃ P : Word, represents (base F) P ∧ (P.map key).Nodup

theorem zeroRootReads (w : supported W (base F)) (b : balanced W)
    (n : stable F) (i : Nat) (m : i ∈ axes8) :
    TwoHoles.reads (atBit W i) = 0 := by
  obtain ⟨P,cov,nd⟩ := n
  obtain ⟨S,s,_,obs,r⟩ := relocate cov w
  have bal : balanced S := fun y => (obs y).trans (b y)
  have gone : ∀ k, single k → subsum S k = subsum [] k := fun _ z => vanish nd s bal z
  rw [←r i m,sameReads gone i]
  rfl

/-- After canceling the root contribution, only the inputs touching
stripes 1 and 2 contribute to the eight requested signatures. -/
theorem endForest (w : supported W (base F)) (b : balanced W) (n : stable F)
    (eq : ∀ i ∈ TwoHoles.axes8, TwoHoles.reads (TwoHoles.atBit T i) ^^^
      TwoHoles.reads (TwoHoles.atBit W i) = TwoHoles.columnSig i)
    (h : known T U) (a : ∀ t ∈ T, t.2 ∈ inputs ∨ t.2 &&& TwoHoles.in12 = 0) :
    16 ≤ (T.filter TwoHoles.touching1or2).length + U.length := by
  apply inputSigns
  · intro t m
    obtain ⟨v,y⟩ := List.mem_filter.mp m
    exact (a t v).resolve_right (bne_iff_ne.mp y)
  · exact fun t m => h t (List.mem_filter.mp m).1
  intro i mi
  have q := eq i mi
  rw [zeroRootReads w b n i mi,zerosR] at q
  rw [filteredEq _ _ mi]
  exact q

#print axioms endForest
end MC.Cut.Strip.Fold.Triad.Exterior
