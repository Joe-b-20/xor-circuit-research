import OneTarget
import ExitSeed
import TwinExit
import SecondPure
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}

/-- A correction is the visible value of an actual gate at which two nonzero
copies of the opposite low stripe cancel. Track only useful visible values. -/
def Correction (F : List Gate) (i j : Nat) (g : Gate) : Prop :=
  g ∈ F ∧ Core.reaches F (Core.singleBlock i) (val g) ∧ val g ∉ stage F ∧
  nib j g.1 = nib j g.2 ∧ nib j g.1 ≠ 0 ∧ face i (val g) ∈ MC.Side.targets ++ P F i j

/-- Constant output face across cancellation gates suffices. Their number,
and the number of times each value is used, are unrestricted. -/
theorem fourPure (p : Valid F) (s : Triple.Pair i j)
    (same : ∀ a b, Correction F i j a → Correction F i j b →
       face i (val a) = face i (val b)) : 4 ≤ (P F i j).length := by
  obtain ⟨z,m,e⟩ : ∃ z ∈ MC.Side.targets ++ P F i j,
      ∀ b, Correction F i j b → face i (val b) = z := by
    by_cases y : ∃ a, Correction F i j a
    · obtain ⟨a,w⟩ := y
      exact ⟨_,w.2.2.2.2.2,fun b h => same b a h w⟩
    exact ⟨51,List.mem_append.mpr (.inl (by decide)),fun b h => (y ⟨b,h⟩).elim⟩
  have w := seededAt (S:=[z]) p s (fun b a u t d n k _ _ =>
    List.mem_singleton.mpr (e b ⟨a,u,n,t,d,k⟩))
  exact (List.mem_append.mp m).elim (fun h => MC.Side.oneTarget h w)
    (fun h => MC.Side.oneHelper h w)

theorem lockedFour (p : Valid F) (ij : Triple.Pair i j) {X : Mask} (b : Locked F i j X) :
    4 ≤ (P F i j).length := by
  apply fourPure p ij
  rintro a c ⟨m,u,n,t,d,_⟩ ⟨h,v,r,s,e,_⟩
  rw [exitUnique p ij b m u n t d h v r s e]

/-- The last possible three-block set at 76 physical gates and routed cost
95 is impossible. The extra count comes from the two different projections. -/
theorem no95 (p : Core.Least F) (l : F.length ≤ 76) (c : routedCost F = 95) : False := by
  have a : 9 ≤ (F.filter Triple.helper).length := by
    rcases forced95 p l c with ⟨X,b⟩|⟨Y,b⟩
    · exact ninePure p.valid (.inl ⟨rfl,rfl⟩) (lockedFour p.valid (.inl ⟨rfl,rfl⟩) b)
    exact ninePure p.valid (.inr ⟨rfl,rfl⟩) (lockedFour p.valid (.inr ⟨rfl,rfl⟩) b)
  obtain ⟨_,X,Y,s,t,_⟩ := TwoHoles.nineBranch p l c a
  have u := tenPure p.valid (.inl ⟨rfl,rfl⟩) (lockedFour p.valid (.inl ⟨rfl,rfl⟩) s)
    (lockedFour p.valid (.inr ⟨rfl,rfl⟩) t)
  have v := globalNine p l c
  omega

theorem cost96 (p : Core.Least F) (l : F.length ≤ 76) :
    96 ≤ routedCost F ∧ 20 + Routes.absent F ≤ Routes.repeats F := by
  have := Drop.charge95all p.valid (by omega)
  have ne : routedCost F ≠ 95 := no95 p l
  have := Routes.balance F
  omega
end
end MC.Cut.Strip.Fold.Triad.TwoGap
