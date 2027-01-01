import ExtraPay
import SingleSupport
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
private theorem disjointPrice (A B P U V W : Gate → Bool)
    (d : ∀ g ∈ F, A g → B g → False)
    (y : ∀ g, A g ∨ B g → P g ∨ U g ∨ V g ∨ W g) :
    (F.filter A).length + (F.filter B).length ≤
      (F.filter P).length + (F.filter U).length + (F.filter V).length + (F.filter W).length := by
  induction F with
  | nil => simp
  | cons g F ih =>
    have i := ih (fun x m => d x (List.mem_cons_of_mem g m))
    have j := d g List.mem_cons_self
    have k := y g
    simp only [List.filter_cons]
    grind only [List.length_cons]

theorem price057 (p : Valid F) (h : affected F ⊆ [0, 5, 7])
    (ex : ∀ g ∈ F, activePair 5 6 g → active 0 g → False) :
    kept F + Bundle.size (plan F) 2 + Bundle.size (plan F) 3 + Bundle.size (plan F) 4 + 40 ≤
      F.length + Joint.paid F 5 + Joint.paid F 6 + Joint.paid F 0 := by
  let P := fun g : Gate => (activePair 5 6 g || active 0 g) && !(stage F).contains (val g)
  have s : [2, 3, 4] ⊆ positions := by decide
  have c := cleanOf F s h (by decide)
  have b := separate p s (by decide) c P (by
    intro g m q
    obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp q
    have v : val g ∉ stage F := by simpa using e
    rintro (x|⟨i,a,u⟩)
    · exact v x
    have y := inside p s c m a u
    have z := (show ∀ j ∈ [2, 3, 4], Lens.window j &&& (stripe 5 ||| stripe 6 ||| stripe 0) = 0 by
      native_decide) i a
    unfold seeAt at y
    simp only [activePair,active,Bool.or_eq_true,bne_iff_ne] at d
    bv_decide)
  have cnt := disjointPrice (activePair 5 6) (active 0) P (Joint.used (stage F) 5)
      (Joint.used (stage F) 6) (Joint.used (stage F) 0) ex (by
    intro g a
    by_cases u : val g ∈ stage F
    · right
      have r := List.contains_iff_mem.mpr u
      rcases a with q|q
      · rcases Bool.or_eq_true_iff.mp q with t|t
        · exact .inl (Bool.and_eq_true_iff.mpr ⟨r,t⟩)
        exact .inr (.inl (Bool.and_eq_true_iff.mpr ⟨r,t⟩))
      exact .inr (.inr (Bool.and_eq_true_iff.mpr ⟨r,q⟩))
    exact .inl (Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr a, by simpa using u⟩))
  have l := planSize F [2, 3, 4]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at b l
  have x := Multi.adjacent (i:=5) p (by decide)
  rw [Multi.pair_eq,show (5+1)%8=6 by decide,show Multi.requirement 5=25 by decide] at x
  have y := activeBound p (k:=0) (by decide)
  unfold Joint.paid
  omega


theorem paid057 (p : Valid F) (h : Saturated F) (sub : affected F ⊆ [0, 5, 7]) : 77 ≤ F.length := by
  obtain ⟨P,a,v,t,e⟩ := h.1
  obtain ⟨b,d⟩ := Bundle.Stage.cut057 v (by omega)
  rw [a] at b d
  have u2 := Core.minimumHere (r:=2) p h (by decide) e
  have u3 := Core.minimumHere (r:=3) p h (by decide) e
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u2 u3
  have s : [2, 3, 4] ⊆ positions := by decide
  have q := physicalFamily p s (by decide) (cleanOf F s sub (by decide)) (D:=[7])
    (by decide) (by native_decide) (by decide) 0 5 (by native_decide) (by native_decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (5:Nat) ≠ 0),Nat.add_zero] at q
  apply Nat.le_of_not_gt;intro small
  have cap : (F.filter (activePair 0 5)).length ≤ 30 := by omega
  have z := price057 p sub (fun g m l r => SingleSupport.away05 p cap g m r l)
  omega

theorem price367 (p : Valid F) (h : affected F ⊆ [3, 6, 7])
    (ex : ∀ g ∈ F, activePair 3 4 g → active 6 g → False) :
    kept F + Bundle.size (plan F) 0 + Bundle.size (plan F) 1 + Bundle.size (plan F) 2 + 43 ≤
      F.length + Joint.paid F 3 + Joint.paid F 4 + Joint.paid F 6 := by
  let P := fun g : Gate => (activePair 3 4 g || active 6 g) && !(stage F).contains (val g)
  have s : [0, 1, 2] ⊆ positions := by decide
  have c := cleanOf F s h (by decide)
  have b := separate p s (by decide) c P (by
    intro g m q
    obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp q
    have v : val g ∉ stage F := by simpa using e
    rintro (x|⟨i,a,u⟩)
    · exact v x
    have y := inside p s c m a u
    have z := (show ∀ j ∈ [0, 1, 2], Lens.window j &&& (stripe 3 ||| stripe 4 ||| stripe 6) = 0 by
      native_decide) i a
    unfold seeAt at y
    simp only [activePair,active,Bool.or_eq_true,bne_iff_ne] at d
    bv_decide)
  have cnt := disjointPrice (activePair 3 4) (active 6) P (Joint.used (stage F) 3)
      (Joint.used (stage F) 4) (Joint.used (stage F) 6) ex (by
    intro g a
    by_cases u : val g ∈ stage F
    · right
      have r := List.contains_iff_mem.mpr u
      rcases a with q|q
      · rcases Bool.or_eq_true_iff.mp q with t|t
        · exact .inl (Bool.and_eq_true_iff.mpr ⟨r,t⟩)
        exact .inr (.inl (Bool.and_eq_true_iff.mpr ⟨r,t⟩))
      exact .inr (.inr (Bool.and_eq_true_iff.mpr ⟨r,q⟩))
    exact .inl (Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr a, by simpa using u⟩))
  have l := planSize F [0, 1, 2]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at b l
  have x := Multi.adjacent (i:=3) p (by decide)
  rw [Multi.pair_eq,show (3+1)%8=4 by decide,show Multi.requirement 3=28 by decide] at x
  have y := activeBound p (k:=6) (by decide)
  unfold Joint.paid
  omega


theorem paid367 (p : Valid F) (h : Saturated F) (sub : affected F ⊆ [3, 6, 7]) : 77 ≤ F.length := by
  obtain ⟨P,a,v,t,e⟩ := h.1
  obtain ⟨b,d⟩ := Bundle.Stage.cut367 v (by omega)
  rw [a] at b d
  have u0 := Core.minimumHere (r:=0) p h (by decide) e
  have u2 := Core.minimumHere (r:=2) p h (by decide) e
  have u5 := Core.minimumHere (r:=5) p h (by decide) e
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u0 u2 u5
  have s : [0, 1, 2, 5] ⊆ positions := by decide
  have q := physicalFamily p s (by decide) (cleanOf F s sub (by decide)) (D:=[])
    (by decide) (by native_decide) (by decide) 3 6 (by native_decide) (by native_decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_nil,
    if_neg (by decide : (6:Nat) ≠ 3),Nat.add_zero] at q
  apply Nat.le_of_not_gt;intro small
  have cap : (F.filter (activePair 3 6)).length ≤ 30 := by omega
  have z := price367 p sub (SingleSupport.away36 p cap)
  omega

end
end MC.Cut.Strip.Fold.Triad.Physical
