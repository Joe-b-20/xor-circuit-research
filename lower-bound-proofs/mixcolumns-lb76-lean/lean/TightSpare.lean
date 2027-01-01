import SpareFlow
import PathTime
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g : Gate} {x y : Mask}
theorem visibleSpare (p : Valid F) (c : Clean F [5,6]) (sp : ordinarySpare F) :
    (F.filter fun g => !Triple.quiet (val g)).length + 26 + Joint.paid F 1 + Joint.paid F 2 + (spare F).length +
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
  have sep (g : Gate) (m : g ∈ F) (h : spareGate F [5,6,7] 2 g) : ¬ W g := by
    obtain ⟨j,k⟩ := sp _ (List.mem_filter.mpr ⟨m,h⟩)
    have q : Triple.quiet (val g) := by
      simp only [Triple.quiet,act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at j k ⊢
      unfold val;bv_decide
    unfold spareGate at h
    have o := (of_decide_eq_true h).2.2.2
    simp [W,K,Seventh.raw,q,o]
  have joined (G : List Gate) (sub : G ⊆ F) :
      (G.filter (fun g => W g || spareGate F [5,6,7] 2 g)).length =
      (G.filter W).length + (G.filter (spareGate F [5,6,7] 2)).length := by
    induction G with
    | nil => rfl
    | cons g G ih =>
      have d := sep g (sub List.mem_cons_self)
      have e := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  have h := Physical.separate p (by decide) (by decide) c (fun g => W g || spareGate F [5,6,7] 2 g) (by
    intro g m u
    rcases Bool.or_eq_true_iff.mp u with u|u
    case inr =>
      unfold spareGate at u
      have z := (of_decide_eq_true u).1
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
  unfold spare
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

theorem tightSpare (p : Valid F) (l : F.length ≤ 76) (s : affected F ⊆ [0,2,3])
    (sp : ordinarySpare F)
    (h : 2 ≤ Joint.paid F 1 + Joint.paid F 2 + (spare F).length + (if Joint.paid F 4 = 0 then 0 else 1)) :
    primary (col 2) ⊆ (exits2 F).map val ∧ (Exterior.roots F).Nodup ∧
    (F.filter Seventh.incoming).length = 15 := by
  have c := cleanOf F (by decide : [5,6,7] ⊆ positions) s (by decide)
  have w := visibleSpare p (cleanOf F (by decide : [5,6] ⊆ positions) s (by decide)) sp
  obtain ⟨b,cap,_⟩ := rankRise p c l
  have u := arbitraryClean p c
  have a : (bank F).length = Joint.paid F 1 + Joint.paid F 2 + (spare F).length := by
    unfold bank Joint.paid
    simp only [List.length_map,List.length_append]
  have := Triple.sixteen p
  have := Triple.extraCost F
  have := TwoGap.jointTen p
  unfold LastPressure.pressure at u
  unfold fees at b
  have ten : (F.filter Triple.helper).length = 10 := by omega
  have i := (fifteen76 p c l).1
  have := Seventh.counts F
  have := TwoGap.Shear.seven p (by omega)
  have inc : (F.filter Seventh.incoming).length = 15 := by omega
  have d := auxCount p c
  exact ⟨quietExits p c sp (by omega),Exterior.unique p (by omega) (by omega) (by omega),inc⟩

theorem ordinaryPaths (p : Valid F) (l : F.length ≤ 76) (s : affected F ⊆ [0,2,3])
    (sp : ordinarySpare F)
    (h : 2 ≤ Joint.paid F 1 + Joint.paid F 2 + (spare F).length + (if Joint.paid F 4 = 0 then 0 else 1)) :
    ∃ L U, (∀ a ∈ L, a.2 ∈ wires F ∧ Triple.quiet a.2 ∧ a.2 ∉ primary (col 2)) ∧
      (Innovations.sums (L.map Prod.snd)).Nodup ∧
      Exterior.subsum L 1 = row 2 ∧ Exterior.subsum L 2 = row 10 ∧ Exterior.subsum L 4 = row 18 ∧
      Exterior.subsum L 8 = row 26 ∧ U.length ≤ 5 ∧ Exterior.known L U ∧ Exterior.early F L := by
  obtain ⟨e,n,q⟩ := tightSpare p l s sp h
  obtain ⟨L,U,eq,a,b,c,d,z,t,u⟩ := Exterior.timedPaths p e n
  obtain ⟨nd,mem⟩ := Exterior.safeLabels p e q
  rw [←eq] at mem nd
  exact ⟨L,U,(fun _ w => mem _ (List.mem_map_of_mem w)),nd,a,b,c,d,z,t,u⟩
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
