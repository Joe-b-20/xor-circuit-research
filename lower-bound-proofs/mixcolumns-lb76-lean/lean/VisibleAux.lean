import ForestCertificate
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g : Gate} {x y : Mask}
theorem visibleAux (p : Valid F) (cl : Clean F [5,6,7]) :
    (F.filter fun g => !Triple.quiet (val g)).length + 26 + (F.filter aux2).length +
    (if Joint.paid F 4 = 0 then 0 else 1) ≤ F.length := by
  let K := fun g => (primary (col 2)).contains (val g)
  have inc : primary (col 2) ⊆ (F.filter K).map val := by
    intro x m
    obtain ⟨g,k,rfl⟩ := hasGate p m
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨k,List.contains_iff_mem.mpr m⟩)
  have cnt := subLen (show (primary (col 2)).Nodup by native_decide) inc
  rw [List.length_map,show (primary (col 2)).length = 4 by decide] at cnt
  have apart (g : Gate) (h : K g) : ¬Seventh.raw F g := by
    have t := List.contains_iff_mem.mp (show (primary (col 2)).contains (val g) from h)
    have q := List.all_eq_true.mp (show (primary (col 2)).all Triple.quiet by native_decide) _ t
    simp [Seventh.raw,q]
  have all (G : List Gate) : (G.filter K).length + (G.filter (Seventh.raw F)).length =
      (G.filter (fun g => K g || Seventh.raw F g)).length := by
    induction G with
    | nil => simp
    | cons g G ih =>
      have d := apart g
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  let W := fun g => K g || Seventh.raw F g
  let eligible := fun g => spareGate F [5,6,7] 2 g && aux2 g
  have c : Clean F [5,6] := fun i m => cl i ((by decide : [5,6] ⊆ [5,6,7]) m)
  have count : (F.filter aux2).length ≤ Joint.paid F 1 + Joint.paid F 2 + (F.filter eligible).length := by
    let B := F.filter (Joint.used (stage F) 1) ++ F.filter (Joint.used (stage F) 2) ++ F.filter eligible
    have sub : F.filter aux2 ⊆ B := by
      intro g m
      obtain ⟨k,b⟩ := List.mem_filter.mp m
      rcases auxType p cl k b with ⟨_,h|h⟩|h
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨k,h⟩))))
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨k,h⟩))))
      exact List.mem_append.mpr (.inr (List.mem_filter.mpr
        ⟨k,Bool.and_eq_true_iff.mpr ⟨(List.mem_filter.mp h).2,b⟩⟩))
    simpa only [B,Joint.paid,List.length_append] using subLen ((gatesND p.fr).filter _) sub
  have sep (g : Gate) (_m : g ∈ F) (h : eligible g) : ¬ W g := by
    have b := (Bool.and_eq_true_iff.mp h).2
    simp only [aux2,Bool.and_eq_true,Bool.not_eq_true'] at b
    simpa [W,K,Seventh.raw,b.1.1] using b.2
  have joined (G : List Gate) (sub : G ⊆ F) :
      (G.filter (fun g => W g || eligible g)).length =
      (G.filter W).length + (G.filter (eligible)).length := by
    induction G with
    | nil => rfl
    | cons g G ih =>
      have d := sep g (sub List.mem_cons_self)
      have e := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  have h := Physical.separate p (by decide) (by decide) c (fun g => W g || eligible g) (by
    intro g m u
    rcases Bool.or_eq_true_iff.mp u with u|u
    case inr =>
      have w := (Bool.and_eq_true_iff.mp u).1
      unfold spareGate at w
      have z := (of_decide_eq_true w).1
      rintro (a|⟨j,t,w⟩)
      · exact z (.inl a)
      exact z (.inr ⟨j,(by decide : [5,6] ⊆ [5,6,7]) t,w⟩)
    rcases Bool.or_eq_true_iff.mp u with v|v
    · exact noOther p (by decide) c m (by decide : 2 ∈ positions) (by decide) (List.contains_iff_mem.mp v)
    obtain ⟨v,n⟩ := Bool.and_eq_true_iff.mp v
    rintro (a|⟨j,t,w⟩)
    · simp [a] at n
    have e := Physical.inside p (by decide) c m t w
    have a : Lens.window j &&& (stripe 0 ||| stripe 3 ||| stripe 7) = 0 := by
      simp at t;rcases t with rfl|rfl <;> decide
    unfold seeAt at e
    simp [Triple.quiet,act,Triple.high] at v
    bv_decide)
  rw [joined F (List.Subset.refl _)] at h
  unfold W at h
  rw [←all] at h
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
  have := Seventh.price F F
  obtain ⟨d,P,_,e,v,_,_,w⟩ := regionMinimum p
  have a := Bundle.Stage.tail56 v
  have y := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at y
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at y
  simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,e] at a
  have x5 := w 5 (by decide)
  have x6 := w 6 (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at x5 x6
  unfold Joint.paid at *
  omega

end
end MC.Cut.Strip.Fold.Triad.TwoHoles
