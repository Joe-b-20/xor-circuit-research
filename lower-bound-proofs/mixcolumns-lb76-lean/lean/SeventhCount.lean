import SeventhCode
namespace MC.Cut.Strip.Fold.Triad.Seventh
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
open Triple

theorem litQuiet {x : Mask} : shape.lit x = !Triple.quiet x := by
  simp only [Code.lit,shape,Triple.quiet,Triple.act,Triple.high]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_decide

theorem counts (F : List Gate) :
    (F.filter incoming).length + (F.filter Triple.live).length + (F.filter highOnly).length ≤
      (F.filter (fun g => !Triple.quiet (val g))).length := by
  induction F with
  | nil => simp
  | cons g G ih =>
    have n : act (val g) → Triple.quiet (val g) = false := fun e => by simp [Triple.quiet,e]
    rw [List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons]
    simp only [highOnly,Code.mix,litQuiet,Triple.live,Triple.feed,incoming]
    grind only [List.length_cons]

def raw (F : List Gate) (g : Gate) := !Triple.quiet (val g) && !(stage F).contains (val g)
theorem price (F G : List Gate) :
    (G.filter (fun g => !Triple.quiet (val g))).length ≤
      (G.filter (raw F)).length + (G.filter (Joint.used (stage F) 0)).length +
      (G.filter (Joint.used (stage F) 3)).length + (G.filter (Joint.used (stage F) 7)).length := by
  induction G with
  | nil => simp
  | cons g G ih =>
    have h : Triple.quiet (val g) = false →
        raw F g ∨ Joint.used (stage F) 0 g ∨ Joint.used (stage F) 3 g ∨ Joint.used (stage F) 7 g := by
      intro n
      by_cases s : val g ∈ stage F
      · right
        simp [Joint.used,s]
        simp [Triple.quiet,act,Triple.high] at n
        bv_decide
      left
      simp [raw,s,n]
    rw [List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons]
    grind only [List.length_cons]

theorem physicalBound (p : Routes.Valid F) (c : Clean F [2,5,6]) :
    kept F + Routes.size F 2 + Routes.size F 5 + Routes.size F 6 +
      (F.filter (fun g => !Triple.quiet (val g))).length ≤
      F.length + Joint.paid F 0 + Joint.paid F 3 + Joint.paid F 7 := by
  have h := Physical.separate p (by decide) (by decide) c (raw F) (by
    intro g m u
    obtain ⟨v,n⟩ := Bool.and_eq_true_iff.mp u
    rintro (a|⟨j,t,w⟩)
    · simp [a] at n
    have e := Physical.inside p (by decide) c m t w
    have a : Lens.window j &&& (stripe 0 ||| stripe 3 ||| stripe 7) = 0 := by
      simp at t;rcases t with rfl|rfl|rfl <;> decide
    unfold seeAt at e
    simp [Triple.quiet,act,Triple.high] at v
    bv_decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
  have := price F F
  unfold Joint.paid;omega
end
end MC.Cut.Strip.Fold.Triad.Seventh
