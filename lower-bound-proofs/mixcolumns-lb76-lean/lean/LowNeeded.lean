import ExitSeed
import SingleCost
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}

theorem seedCover (F : List Gate) (i j : Nat) : D F i j ⊆ MC.Side.targets :=
  fun _ m => (List.mem_filter.mp m).1

theorem seedLow (v : MC.Side.Val) (m : v ∈ D F i j) :
    (∃ a ∈ M F i j, nib i (val a) = v.extractLsb' 0 4) ∨
    (∃ a ∈ M F i j, ∃ b ∈ M F i j, nib j (val a) = nib j (val b) ∧
      nib i (val a) ^^^ nib i (val b) = v.extractLsb' 0 4) := by
  rcases of_decide_eq_true (List.mem_filter.mp m).2 with ⟨a,r,b,s,c,_,e⟩|d
  · refine .inr ⟨a,r,b,s,c,?_⟩
    rw [←e];unfold face;bv_decide
  exact .inl d

theorem needsAll (p : Valid F) (s : Triple.Pair i j) (n : (P F i j).length = 0) :
    MC.Side.targets ⊆ D F i j := by
  have z := List.length_eq_zero_iff.mp n
  have w := seededFree p s
  rw [z,List.nil_append] at w
  have check : ∀ a ∈ MC.Side.base ++ MC.Side.targets, ∀ b ∈ MC.Side.base ++ MC.Side.targets,
      a ^^^ b ∈ MC.Side.targets → a = 0 ∨ b = 0 := by native_decide
  have all (x : MC.Side.Val) (m : MC.Side.ReachWith [] (D F i j) x) :
      x ∈ MC.Side.base ∨ x ∈ D F i j := by
    induction m with
    | base b => exact .inl b
    | seed q => exact .inr q
    | @step a b _ _ u h k =>
      have t := u.resolve_right (by simp)
      have inc := seedCover F i j
      rcases check a (List.mem_append.mpr (h.imp_right (fun m => inc m)))
        b (List.mem_append.mpr (k.imp_right (fun m => inc m))) t with rfl|rfl
      · simpa using k
      simpa using h
  intro t m
  exact (all _ (w t m)).resolve_left
    ((show ∀ a ∈ MC.Side.targets, a ∉ MC.Side.base by native_decide) t m)

theorem oneNeedsSix (p : Valid F) (s : Triple.Pair i j) (n : (P F i j).length = 1) :
    6 ≤ (D F i j).length :=
  MC.Side.singleCost n (seedCover F i j) (seededFree p s)

def bothLow (g : Gate) := (nib 0 (val g), nib 3 (val g))

theorem lowNeeded (p : Valid F) (n : (P F 0 3).length = 0) (l : (P F 3 0).length = 0)
    (U : List (Nib × Nib)) (h : (M F 0 3).map bothLow ⊆ U) :
    (∀ t ∈ ([3,6,12,9,14,13,11,7] : List Nib),
       (∃ v ∈ U, v.1 = t) ∨ ∃ v ∈ U, ∃ w ∈ U, v.2 = w.2 ∧ v.1 ^^^ w.1 = t) ∧
    (∀ t ∈ ([3,6,12,9,14,13,11,7] : List Nib),
       (∃ v ∈ U, v.2 = t) ∨ ∃ v ∈ U, ∃ w ∈ U, v.1 = w.1 ∧ v.2 ^^^ w.2 = t) := by
  have cover : ([3,6,12,9,14,13,11,7] : List Nib) ⊆
      MC.Side.targets.map (fun v => v.extractLsb' 0 4) := by native_decide
  have A : ∀ g ∈ M F 0 3, bothLow g ∈ U := fun g m => h (List.mem_map.mpr ⟨g,m,rfl⟩)
  have B : ∀ g ∈ M F 3 0, bothLow g ∈ U := by
    intro g m
    apply A
    simp only [M,List.mem_filter,Bool.and_eq_true] at m ⊢
    exact ⟨m.1,⟨m.2.1.1,m.2.2⟩,m.2.1.2⟩
  constructor
  · intro t m
    obtain ⟨v,u,rfl⟩ := List.mem_map.mp (cover m)
    rcases seedLow v (needsAll p (.inl ⟨rfl,rfl⟩) n u) with ⟨a,e,z⟩|⟨a,e,b,f,k,z⟩
    · exact .inl ⟨_,A a e,z⟩
    exact .inr ⟨_,A a e,_,A b f,k,z⟩
  intro t m
  obtain ⟨v,u,rfl⟩ := List.mem_map.mp (cover m)
  rcases seedLow v (needsAll p (.inr ⟨rfl,rfl⟩) l u) with ⟨a,e,z⟩|⟨a,e,b,f,k,z⟩
  · exact .inl ⟨_,B a e,z⟩
  exact .inr ⟨_,B a e,_,B b f,k,z⟩
end
end MC.Cut.Strip.Fold.Triad.TwoGap
