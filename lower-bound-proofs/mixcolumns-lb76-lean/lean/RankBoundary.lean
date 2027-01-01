import RankThree
namespace MC.Cut.Strip.RankEdit.Pair
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Kind
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G Q D : List Gate} {g : Gate} {X Y x y : Mask} {i j t w : Nat}
variable {A B : Board} {ρ : Mask → Mask} {I J : Word} {u v : Nib} {P : Bundle.Plan}
open Routes Lens Flow Trail Portals Harbor

open Fold.Bridge
/-- Only the fields of the old three-way case split used below. -/
def patterns (F : List Gate) :=
  ∃ r s X, (∀ t, ∀ a ∈ arrivals F t, t=r ∨ t=s) ∧
    (arrivals F r).length=2 ∧ X ∈ stage F ∧
    (∀ a ∈ arrivals F r, Portals.signal F a=X) ∧
      ((∃ a, arrivals F s = [a]) ∨
       ((∀ a ∈ arrivals F s, Portals.signal F a ∈ stage F) ∧
        ∃ a b c, arrivals F s = [a,b,c] ∧
          Portals.signal F a ^^^ Portals.signal F b ^^^ Portals.signal F c = 0) ∨
       ∃ Y ∈ stage F, ∀ a ∈ arrivals F s, Portals.signal F a = Y)

/-- Either three basis elements or three and exactly one sum.
In the former case a single charged entry introduces two of the elements. -/
def survivors (F : List Gate) :=
  (∃ X s, ∃ a ∈ arrivals F s, three F X a.2.1 a.2.2 ∧
      (∀ z, Foreign F z → z=X ∨ z=a.2.1 ∨ z=a.2.2) ∧
      ∀ j ∈ usesAt F a.2, j ≠ a.1 → rawIn F j a.2.1=0 ∧ rawIn F j a.2.2=0) ∨
  (∃ X Y Z, three F X Y Z ∧ Foreign F (Y ^^^ Z) ∧
      ∀ z, Foreign F z → z=X ∨ z=Y ∨ z=Z ∨ z=Y ^^^ Z)

theorem boundary (p : Valid F) (ind : Independent3 F) (old : patterns F) :
    survivors F := by
  obtain ⟨r,s,X,cov,count,st,lefts,d⟩ := old
  have fx : Foreign F X := by
    obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil _ (show arrivals F r ≠ [] by
      intro e;rw [e] at count;contradiction)
    have z := lefts a m
    exact z ▸ stageForeign p m (z.symm ▸ st)
  rcases d with ⟨a,h⟩|⟨v,a,b,c,h,z⟩|⟨Y,sy,t⟩
  · have m : a ∈ arrivals F s := by simp [h]
    refine .inl ⟨X,s,a,m,doubleShape p ind st fx m ?_⟩
    intro t b n
    rcases cov t b n with e|e
    · subst t; exact .inr (lefts _ n)
    subst t;exact .inl (by simpa [h] using n)
  · have fm (x) (m : x ∈ arrivals F s) := stageForeign p m (v _ m)
    have w : Portals.signal F c = Portals.signal F a ^^^ Portals.signal F b := by bv_decide
    have slots (x) (f : Foreign F x) : x=X ∨ x=Portals.signal F a ∨ x=Portals.signal F b ∨
        x=Portals.signal F a ^^^ Portals.signal F b := by
      obtain ⟨nz,t,o,m,u⟩ := f
      rcases cov _ _ m with k|k
      · subst t
        have e := lefts _ m
        exact .inl ((stageArm p m (e.symm ▸ st) nz u).trans e)
      subst t
      have e := stageArm p m (v _ m) nz u
      simp only [h,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · exact .inr (.inl e)
      · exact .inr (.inr (.inl e))
      exact .inr (.inr (.inr (e.trans w)))
    have k := force ind slots
    refine .inr ⟨X,Portals.signal F a,Portals.signal F b,⟨fx,fm a (by simp [h]),
      fm b (by simp [h]),k.1,k.2⟩,?_,slots⟩
    rw [←w];exact fm c (by simp [h])
  · apply (noUniformPair p ind st sy _).elim
    intro i a m
    rcases cov _ _ m with k|k
    · subst i; exact .inl (lefts a m)
    subst i;exact .inr (t a m)

end
end MC.Cut.Strip.RankEdit.Pair
