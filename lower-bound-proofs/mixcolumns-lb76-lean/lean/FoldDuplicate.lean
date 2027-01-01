import FoldLift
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
variable {o b' z' : Spot} {X Y : Mask}
open Classical

theorem mate (p : Valid F) (v : arrivals F r = [a,d,o,b'])
    (q : Ripple.Paired (signal F a) (signal F d) (signal F o) (signal F b'))
    (m : z' ∈ arrivals F r) : ∃ k ∈ arrivals F r, k ≠ z' ∧ signal F k = signal F z' := by
  have nd : (arrivals F r).Nodup := (slotsDistinct p).filter _
  simp [v] at nd m ⊢
  unfold Ripple.Paired at q
  grind

theorem duplicateEntry (p : Valid F) (l : (arrivals F r).length = 4)
    (e : (arrivals F r).map Prod.snd ⊆ G) (c : G.length ≤ 3) :
    ∃ j g, dropHigh j ∧ block j = r ∧ (j-1,g) ∈ arrivals F r ∧ (j,g) ∈ arrivals F r := by
  apply Classical.byContradiction;intro n
  have nd : ((arrivals F r).map Prod.snd).Nodup := by
    refine injMapND ((slotsDistinct p).filter _) ?_
    rintro ⟨i,g⟩ m ⟨j,h⟩ y eq
    change g = h at eq;subst h
    by_cases z : i = j
    · rw [z]
    obtain ⟨_,u,a,_⟩ := arrival.mp m
    obtain ⟨_,w,b,_⟩ := arrival.mp y
    have ai : block i = r := a
    have bj : block j = r := b
    rcases sameBlock (List.mem_filter.mp u).1 (List.mem_filter.mp w).1 z (ai.trans bj.symm) with
      ⟨d,rfl⟩|⟨d,rfl⟩
    · exact (n ⟨_,_,d,bj,m,y⟩).elim
    exact (n ⟨_,_,d,ai,y,m⟩).elim
  have a := subLen nd e;rw [List.length_map,l] at a;omega

theorem narrowDamage (p : Valid F) (f : affected F = [r]) (e : Edit F ρ)
    (d : dropHigh j) (k : block j = r) (m : (j-1,g) ∈ arrivals F r)
    (n : (j,g) ∈ arrivals F r)
    (S : ∀ a ∈ arrivals F r, signal F a ∈ stage F)
    (l : ∀ a ∈ arrivals F r, a.2 = g ∨ localTo j (signal F a)) : Ripple.changed ρ ≤ 8 := by
  have v : j ∈ positions := (List.mem_filter.mp (arrival.mp n).2.1).1
  have y : Ripple.totalStripe j ≤ 8 := by
    rcases (show j=1 ∨ j=4 by simpa [dropHigh] using d) with rfl|rfl <;> decide
  apply Nat.le_trans _ y
  apply sumBound;intro i u
  unfold Ripple.stripeCost;split
  · exact wrongSize ρ u
  next z =>
    apply Nat.le_of_eq;apply noChange p e f u
    intro a t h
    rcases l _ t with a1|a1
    · rw [a1] at h
      have w : signal F a = signal F (j-1,g) :=
        Classical.byContradiction fun b => Harbor.distinct p t m (S _ t) (S _ m) b a1
      rw [highUser p f d k m n u h z,w];exact hidden p m
    exact (viewLaw u v a1).trans (if_neg z)

end
end MC.Cut.Strip.Fold
