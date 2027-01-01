import SeparationResult
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
noncomputable section
variable {F G : List Gate} {g : Gate}

/-- All quiet, non-stage helpers meeting a stripe of either short window. -/
def outside (F : List Gate) (g : Gate) := Triple.quiet (val g) &&
    ((val g &&& (stripe 4 ||| stripe 5 ||| stripe 6)) != 0) &&
    !(stage F).contains (val g) && !(Exterior.shortRows).contains (val g)

private def shortGate (g : Gate) := Exterior.shortRows.contains (val g)
private def reserve (F : List Gate) (g : Gate) :=
  Seventh.raw F g || shortGate g || outside F g

private theorem eightShort (p : Valid F) : 8 ≤ (F.filter shortGate).length := by
  have sub : Exterior.shortRows ⊆ (F.filter shortGate).map val := by
    intro x m
    have gate : ∃ g ∈ F, val g = x := by
      rcases List.mem_append.mp m with u|u
      · exact Fifth.hasGate p u
      exact Six.hasGate p u
    obtain ⟨g,mg,rfl⟩ := gate
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨mg,List.contains_iff_mem.mpr m⟩)
  have := subLen (show Exterior.shortRows.Nodup by native_decide) sub
  rwa [show Exterior.shortRows.length = 8 by decide,List.length_map] at this

private theorem shortFacts (p : Valid F) (k : shortGate g) :
    Triple.quiet (val g) ∧ val g ∉ stage F ∧
    val g &&& (stripe 4 ||| stripe 5 ||| stripe 6) ≠ 0 := by
  have tab : Exterior.shortRows.all (fun x => Triple.quiet x &&
      nib 5 x != 0 && x &&& stripe 5 != x && x &&& (stripe 4 ||| stripe 5 ||| stripe 6) != 0) := by
    native_decide
  have t := List.all_eq_true.mp tab _ (List.contains_iff_mem.mp k)
  simp only [Bool.and_eq_true,bne_iff_ne] at t
  refine ⟨t.1.1.1,fun h => t.1.2 ?_,t.2⟩
  exact (stageInfo p.fr).2.2.1 _ h 5 (by decide) t.1.1.2

private theorem sumReserve (p : Valid F) (G : List Gate) :
    (G.filter (Seventh.raw F)).length + (G.filter shortGate).length +
    (G.filter (outside F)).length ≤ (G.filter (reserve F)).length := by
  induction G with
  | nil => simp
  | cons g G ih =>
    have a : shortGate g → Triple.quiet (val g) := fun h => (shortFacts p h).1
    have b : outside F g → Triple.quiet (val g) ∧ ¬shortGate g := by
      simp [outside,shortGate]
      grind
    have c : Seventh.raw F g → ¬Triple.quiet (val g) := by simp [Seventh.raw]; grind
    have d : Seventh.raw F g ∨ shortGate g ∨ outside F g → reserve F g := by
      simp [reserve]
      grind
    simp only [List.filter_cons]
    grind only [List.length_cons]

private theorem reserveOutside (p : Valid F) (k : reserve F g) :
    val g ∉ stage F ∧ seeAt 2 (val g) ≠ val g := by
  have off : Lens.window 2 &&& (stripe 0 ||| stripe 3 ||| stripe 7 ||| stripe 4 ||| stripe 5 ||| stripe 6) = 0 :=
    by decide
  rcases Bool.or_eq_true_iff.mp k with v|v
  · rcases Bool.or_eq_true_iff.mp v with a|a
    · simp [Seventh.raw] at a
      refine ⟨a.2,?_⟩
      have n := a.1
      simp [Triple.quiet,Triple.act,Triple.high] at n
      unfold seeAt
      bv_decide
    obtain ⟨_,n,e⟩ := shortFacts p a
    refine ⟨n,?_⟩
    unfold seeAt
    bv_decide
  simp [outside] at v
  refine ⟨v.1.2,?_⟩
  have m := v.1.1.2
  unfold seeAt
  bv_decide

private theorem reserveCount (p : Valid F) :
    8 + Exterior.visible F + Joint.paid F 1 + Joint.paid F 2 + Joint.paid F 4 +
    Joint.paid F 5 + Joint.paid F 6 + (F.filter (outside F)).length ≤
      kept F + (F.filter (reserve F)).length := by
  have := sumReserve p F
  have := eightShort p
  have := Seventh.price F F
  have t := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at t
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at t
  unfold Exterior.visible
  unfold Joint.paid at *
  omega

private theorem secondCost (p : Valid F) :
    12 ≤ Bundle.size (plan F) 2 + Joint.paid F 2 + Joint.paid F 1 := by
  have v := validPlan p
  have b := (Bundle.Stage.linkCost v (i:=2) (by decide)).2.1
  have q : Bundle.Stage.gain (plan F) (prev 2) ≤ Joint.paid F 1 :=
    (Bundle.Stage.charge v (i:=prev 2) (by decide)).1
  rw [Bundle.Stage.blockCost,if_neg (by decide),if_neg (by decide)] at b
  exact Nat.le_trans b (Nat.add_le_add_left q _)

/-- If block 2 is clean we can keep its whole bill separately. -/
theorem cleanBranchBill (p : Valid F) (c : Clean F [2]) :
    20 + Exterior.visible F + Joint.paid F 4 + Joint.paid F 5 + Joint.paid F 6 +
    (F.filter (outside F)).length ≤ F.length := by
  have a := Physical.separate p (by decide) (by decide) c (reserve F) (by
    intro g m w
    obtain ⟨n,d⟩ := reserveOutside p w
    rintro (v|⟨i,b,u⟩)
    · exact n v
    have e := Physical.inside p (by decide) c m b u
    rw [List.mem_singleton.mp b] at e
    exact d e)
  have b := planSize F [2]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at a b
  have := secondCost p
  have := reserveCount p
  omega

private def otherTwo (F : List Gate) (g : Gate) :=
  twoSet g && !(stage F).contains (val g)

private theorem fourOtherTwo (p : Valid F) : 4 ≤ (F.filter (otherTwo F)).length := by
  have sub : primary (col 2) ⊆ (F.filter (otherTwo F)).map val := by
    intro x m
    obtain ⟨g,mg,rfl⟩ := TwoHoles.hasGate p m
    have tab : (primary (col 2)).all fun y =>
        ((Triple.quiet y && y &&& TwoHoles.in12 != 0) && seeAt 2 y == y) &&
        (nib 2 y != 0 && y &&& stripe 2 != y) := by native_decide
    obtain ⟨k,n⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tab _ m)
    simp only [Bool.and_eq_true,bne_iff_ne] at n
    have ne : val g ∉ stage F := fun h => n.2 ((stageInfo p.fr).2.2.1 _ h 2 (by decide) n.1)
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨mg,Bool.and_eq_true_iff.mpr ⟨k,by simpa using ne⟩⟩)
  have := subLen (show (primary (col 2)).Nodup by native_decide) sub
  rwa [show (primary (col 2)).length = 4 by decide,List.length_map] at this

private theorem countTwo (F G : List Gate) :
    (G.filter twoSet).length ≤ (G.filter (otherTwo F)).length +
    (G.filter (Joint.used (stage F) 1)).length +
    (G.filter (Joint.used (stage F) 2)).length := by
  induction G with
  | nil => simp
  | cons g G ih =>
    have a : twoSet g → otherTwo F g ∨ Joint.used (stage F) 1 g ∨ Joint.used (stage F) 2 g := by
      intro k
      by_cases m : val g ∈ stage F
      · have n : val g &&& TwoHoles.in12 ≠ 0 :=
          bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp k).1).2
        right
        simp [Joint.used,m]
        unfold TwoHoles.in12 at n
        bv_decide
      exact .inl (by simp [otherTwo,m,k])
    simp only [List.filter_cons]
    grind only [List.length_cons]

private theorem disjointTotal (p : Valid F) (G : List Gate) :
    (G.filter (fun g => (stage F).contains (val g))).length +
    (G.filter (otherTwo F)).length + (G.filter (reserve F)).length ≤ G.length := by
  induction G with
  | nil => simp
  | cons g G ih =>
    have a : otherTwo F g → (stage F).contains (val g) = false ∧ seeAt 2 (val g) = val g := by
      simp [otherTwo,twoSet]
      grind
    have b : reserve F g → (stage F).contains (val g) = false ∧ seeAt 2 (val g) ≠ val g := by
      intro h
      simpa using reserveOutside p h
    simp only [List.filter_cons,List.length_cons]
    grind only [List.length_cons]

/-- Disjoint gate charges survive arbitrary branching at every block. -/
theorem generalBranchBill (p : Valid F) :
    12 + Exterior.visible F + Joint.paid F 1 + Joint.paid F 2 + Joint.paid F 4 +
    Joint.paid F 5 + Joint.paid F 6 + (F.filter (outside F)).length ≤ F.length := by
  have := reserveCount p
  have := disjointTotal p F
  have := fourOtherTwo p
  unfold kept at *
  omega

/-- Charge all quiet helpers local to block 2, whether staged or not. -/
theorem branchBill (p : Valid F) :
    12 + Exterior.visible F + (F.filter pure2).length + Joint.paid F 4 +
    Joint.paid F 5 + Joint.paid F 6 + (F.filter (outside F)).length ≤ F.length := by
  have := reserveCount p
  have := disjointTotal p F
  have := countTwo F F
  have := twoRows p
  unfold kept Joint.paid at *
  omega

end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
