import FoldSeven
import FoldMixed
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}
variable {o : Spot} {X Y : Mask}
open Classical

theorem pairedHidden (p : Valid F) (h : r = 0 ∨ r = 3)
    (m : a ∈ arrivals F r) (t1 : t ∈ positions) (k : localTo t (signal F a)) :
    t ≠ 7 := by
  intro l;subst t
  have y := (List.mem_filter.mp (arrival.mp m).2.1).1
  have v : Portals.view a.1 7 := (show ∀ i ∈ positions, block i = 0 ∨ block i = 3 →
    Portals.view i 7 by native_decide) _ y (by rw [(arrival.mp m).2.2.1];exact h)
  exact (arrival.mp m).2.2.2 (((viewLaw y t1 k).trans (if_pos v)).symm.trans (hidden p m))

theorem repeatSmall (p : Valid F) (f : affected F = [r]) (h : r = 0 ∨ r = 3)
    (m : a ∈ arrivals F r) (y : d ∈ arrivals F r) (w : o ∈ arrivals F r)
    (n : signal F a ∉ stage F) (l : signal F d ∈ stage F) (t : signal F o ∈ stage F)
    (q : signal F a = signal F d ^^^ signal F o) (eq : a.2 = d.2)
    (tri : ∀ z ∈ arrivals F r, z = a ∨ z = d ∨ z = o)
    (e : Edit F ρ) : Ripple.changed ρ ≤ 12 := by
  obtain ⟨s,u,k⟩ := laneStage p t (arrival.mp w).2.2.2
  have ne := pairedHidden p h w u k
  have b : Ripple.totalStripe s ≤ 12 := (show ∀ i ∈ positions, i ≠ 7 →
      Ripple.totalStripe i ≤ 12 by native_decide) _ u ne
  apply Nat.le_trans _ b
  apply sumBound;intro j pos
  unfold Ripple.stripeCost;split
  · exact wrongSize ρ pos
  next nv =>
    have hz := (viewLaw pos u k).trans (if_neg nv)
    have key (use : usedAt F j (val a.2)) : seeAt j (signal F d) = 0 := by
      by_cases z : block j = r
      · have ij : a.1 ≠ d.1 := fun t => n ((congrArg (signal F) (Prod.ext t eq)).symm ▸ l)
        have tab : ∀ i ∈ positions, ∀ j ∈ positions, ∀ k ∈ positions,
            block i = block j → block k = block i → i ≠ j → k = i ∨ k = j := by native_decide
        have b := (arrival.mp m).2.2.1
        have c := (arrival.mp y).2.2.1
        rcases tab _ (List.mem_filter.mp (arrival.mp m).2.1).1 _
          (List.mem_filter.mp (arrival.mp y).2.1).1 _ pos (b.trans c.symm) (z.trans b.symm) ij with rfl|rfl
        · have v := hidden p m;unfold seeAt at v hz ⊢;bv_decide
        exact hidden p y
      have a1 := Ripple.externalFull p f m n ⟨pos,z,use⟩
      apply Classical.byContradiction;intro z1
      have b := Lens.intact pos ((stageInfo p.fr).2.2.1 _ l) z1
      have no : signal F o ≠ 0 := (arrival.mp w).2.2.2
      unfold seeAt at a1 b hz;bv_decide
    apply Nat.le_of_eq;apply noChange p e f pos
    intro v y use
    rcases tri _ y with rfl|rfl|rfl
    · have l1 := key use;unfold seeAt at l1 hz ⊢;bv_decide
    · exact key (by rw [eq];exact use)
    exact hz

end
end MC.Cut.Strip.Fold
