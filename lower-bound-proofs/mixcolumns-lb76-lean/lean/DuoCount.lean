import AlignCore

namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint
open Routes Triple
open MC.Side.Optimal

private theorem retainedLabels {K : List Gate} {H : List MC.Side.Val}
    {f : Nib → Nib} {i j : Nat}
    (pr : (K.map (fun g => tuned j i f (val g))).Perm (MC.Side.targets ++ H)) :
    (K.map (label j)).Perm (MC.Side.targets.map low ++ H.map low) := by
  have t := pr.map low
  have eq : (low ∘ (fun g => tuned j i f (val g))) = label j := by
    funext g
    unfold label low tuned Function.comp
    bv_decide
  rw [List.map_map,eq,List.map_append] at t
  exact t

/-- Exchanging one omitted gate exchanges precisely one low label
in the two lists of projected helpers, including multiplicities. -/
theorem labelSwap {F L J K R : List Gate} {H U : List MC.Side.Val} {f q : Nib → Nib}
    {a g : Gate} {i j : Nat} (fac : (L ++ K).Perm (activeList F j))
    (fac' : (J ++ R).Perm (activeList F j))
    (perm : (K.map (fun g => tuned j i f (val g))).Perm (MC.Side.targets ++ H))
    (perm' : (R.map (fun g => tuned j i q (val g))).Perm (MC.Side.targets ++ U))
    (sw : (g :: L).Perm (a :: J)) :
    (label j a :: H.map low).Perm (label j g :: U.map low) := by
  apply List.perm_iff_count.mpr
  intro x
  have v := ((fac.trans fac'.symm).map (label j)).count_eq x
  have w := (sw.map (label j)).count_eq x
  have k := (retainedLabels perm).count_eq x
  have r := (retainedLabels perm').count_eq x
  simp only [List.map_append,List.map_cons,List.count_append,List.count_cons] at v w k r ⊢
  omega

end MC.Cut.Strip.Fold.Triad.TwoGap
