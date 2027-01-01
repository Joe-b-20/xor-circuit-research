import AllPairs
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
private theorem accountMore (A B P U V W : Gate → Bool)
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

theorem disjoint05 (p : Valid F) (h : affected F ⊆ [0,2,5])
    (ex : ∀ g ∈ F, activePair 0 1 g → active 5 g → False) :
    kept F + Bundle.size (plan F) 3 + Bundle.size (plan F) 4 + Bundle.size (plan F) 7 + 40 ≤
      F.length + Joint.paid F 0 + Joint.paid F 1 + Joint.paid F 5 := by
  let P := fun g : Gate => (activePair 0 1 g || active 5 g) && !(stage F).contains (val g)
  have s : [3,4,7] ⊆ positions := by decide
  have c := cleanOf F s h (by decide)
  have b := separate p s (by decide) c P (by
    intro g m q
    obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp q
    have v : val g ∉ stage F := by simpa using e
    rintro (x|⟨i,a,u⟩)
    · exact v x
    have y := inside p s c m a u
    have z := (show ∀ j ∈ [3,4,7], Lens.window j &&& (stripe 0 ||| stripe 1 ||| stripe 5) = 0 by
      native_decide) i a
    unfold seeAt at y
    simp only [activePair,active,Bool.or_eq_true,bne_iff_ne] at d
    bv_decide)
  have cnt := accountMore (activePair 0 1) (active 5) P (Joint.used (stage F) 0)
      (Joint.used (stage F) 1) (Joint.used (stage F) 5) ex (by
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
  have l := planSize F [3,4,7]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at b l
  have x := Multi.adjacent (i:=0) p (by decide)
  rw [Multi.pair_eq,show (0+1)%8=1 by decide,show Multi.requirement 0=25 by decide] at x
  have y := activeBound p (k:=5) (by decide)
  unfold Joint.paid
  omega

end
end MC.Cut.Strip.Fold.Triad.Physical
namespace MC.Cut.Strip.Fold.Triad.Multi
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint Routes
variable {F : List Gate}
theorem extra05 (p : Valid F) (g : Gate) (m : g ∈ F) (a : involved 0 g)
    (b : Physical.active 5 g) : 26 ≤ (F.filter (involved 0)).length := by
  apply Nat.le_of_not_gt
  intro n
  have s : 0 ∈ positions := by decide
  have h := separated F 0
  have r : 18 ≤ (F.filter (both 0)).length := firstCost p.ok s
  have lim : (F.filter (joining F 0)).length ≤ rank 0 := by
    change _ ≤ 7
    omega
  have off : (external 0).all (fun y => y &&& stripe 5 == 0) = true := by native_decide
  have w : val g ∈ wires F := List.mem_append.mpr (.inl (List.mem_map_of_mem m))
  have z := saturated (k:=5) p s lim
    (fun y my => beq_iff_eq.mp (List.all_eq_true.mp off y my)) w (bne_iff_ne.mp a)
  have disj : belt 0 &&& stripe 5 = 0 := by decide
  have nz : val g &&& stripe 5 ≠ 0 := bne_iff_ne.mp b
  unfold outside at z
  bv_decide

end MC.Cut.Strip.Fold.Triad.Multi
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
theorem bound025 (p : Valid F) (h : affected F ⊆ [0,2,5]) :
    kept F + Bundle.size (plan F) 3 + Bundle.size (plan F) 4 + Bundle.size (plan F) 6 + Bundle.size (plan F) 7 + (F.filter (activePair 0 1)).length + 4 ≤ F.length + Joint.paid F 0 + Joint.paid F 1 := by
  have s : [3,4,6,7] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[5])
    (by decide) (by native_decide) (by decide) 0 1 (by native_decide) (by native_decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (1:Nat) ≠ 0),Nat.add_zero] at b
  omega
theorem disjoint06 (p : Valid F) (h : affected F ⊆ [0,2,6])
    (ex : ∀ g ∈ F, activePair 0 1 g → active 6 g → False) :
    kept F + Bundle.size (plan F) 3 + Bundle.size (plan F) 4 + Bundle.size (plan F) 5 + 40 ≤
      F.length + Joint.paid F 0 + Joint.paid F 1 + Joint.paid F 6 := by
  let P := fun g : Gate => (activePair 0 1 g || active 6 g) && !(stage F).contains (val g)
  have s : [3,4,5] ⊆ positions := by decide
  have c := cleanOf F s h (by decide)
  have b := separate p s (by decide) c P (by
    intro g m q
    obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp q
    have v : val g ∉ stage F := by simpa using e
    rintro (x|⟨i,a,u⟩)
    · exact v x
    have y := inside p s c m a u
    have z := (show ∀ j ∈ [3,4,5], Lens.window j &&& (stripe 0 ||| stripe 1 ||| stripe 6) = 0 by
      native_decide) i a
    unfold seeAt at y
    simp only [activePair,active,Bool.or_eq_true,bne_iff_ne] at d
    bv_decide)
  have cnt := accountMore (activePair 0 1) (active 6) P (Joint.used (stage F) 0)
      (Joint.used (stage F) 1) (Joint.used (stage F) 6) ex (by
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
  have l := planSize F [3,4,5]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at b l
  have x := Multi.adjacent (i:=0) p (by decide)
  rw [Multi.pair_eq,show (0+1)%8=1 by decide,show Multi.requirement 0=25 by decide] at x
  have y := activeBound p (k:=6) (by decide)
  unfold Joint.paid
  omega

end
end MC.Cut.Strip.Fold.Triad.Physical
namespace MC.Cut.Strip.Fold.Triad.Multi
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint Routes
variable {F : List Gate}
theorem extra06 (p : Valid F) (g : Gate) (m : g ∈ F) (a : involved 0 g)
    (b : Physical.active 6 g) : 26 ≤ (F.filter (involved 0)).length := by
  apply Nat.le_of_not_gt
  intro n
  have s : 0 ∈ positions := by decide
  have h := separated F 0
  have r : 18 ≤ (F.filter (both 0)).length := firstCost p.ok s
  have lim : (F.filter (joining F 0)).length ≤ rank 0 := by
    change _ ≤ 7
    omega
  have off : (external 0).all (fun y => y &&& stripe 6 == 0) = true := by native_decide
  have w : val g ∈ wires F := List.mem_append.mpr (.inl (List.mem_map_of_mem m))
  have z := saturated (k:=6) p s lim
    (fun y my => beq_iff_eq.mp (List.all_eq_true.mp off y my)) w (bne_iff_ne.mp a)
  have disj : belt 0 &&& stripe 6 = 0 := by decide
  have nz : val g &&& stripe 6 ≠ 0 := bne_iff_ne.mp b
  unfold outside at z
  bv_decide

end MC.Cut.Strip.Fold.Triad.Multi
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
theorem bound026 (p : Valid F) (h : affected F ⊆ [0,2,6]) :
    kept F + Bundle.size (plan F) 3 + Bundle.size (plan F) 4 + Bundle.size (plan F) 5 + Bundle.size (plan F) 7 + (F.filter (activePair 0 1)).length + 4 ≤ F.length + Joint.paid F 0 + Joint.paid F 1 := by
  have s : [3,4,5,7] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[6])
    (by decide) (by native_decide) (by decide) 0 1 (by native_decide) (by native_decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (1:Nat) ≠ 0),Nat.add_zero] at b
  omega
end
end MC.Cut.Strip.Fold.Triad.Physical
