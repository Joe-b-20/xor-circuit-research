import SinglePairBill
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
noncomputable section
variable {F G : List Gate} {g h : Gate}

/-- A nonlocal quiet wire touching the second window, disjoint from
the charges already recorded on stripes four and six. -/
def foreignOnly2 (g : Gate) :=
  Triple.quiet (val g) && val g &&& TwoHoles.in12 != 0 &&
    !Physical.active 4 g && !Physical.active 6 g && seeAt 2 (val g) != val g

private theorem stage5 (p : Valid F) (k : Joint.used (stage F) 5 g) :
    Triple.quiet (val g) ∧ ¬quiet46 g ∧ ¬twoSet g ∧ ¬foreignOnly2 g := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp k
  have n : val g &&& stripe 5 ≠ 0 := bne_iff_ne.mp v
  have a : nib 5 (val g) ≠ 0 := by unfold nib;unfold stripe at n;bv_decide
  have w : val g &&& stripe 5 = val g :=
    (stageInfo p.fr).2.2.1 _ (List.contains_iff_mem.mp u) 5 (by decide) a
  simp [quiet46,twoSet,foreignOnly2,Triple.quiet,Triple.act,Triple.high,
    TwoHoles.in12,Physical.active,stripe]
  unfold stripe at w
  bv_decide

private theorem local2 (k : twoSet g) :
    Triple.quiet (val g) ∧ ¬quiet46 g ∧ ¬foreignOnly2 g := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp k
  have a : seeAt 2 (val g) = val g := beq_iff_eq.mp v
  refine ⟨(Bool.and_eq_true_iff.mp u).1,?_,by simp [foreignOnly2,a]⟩
  intro t
  have b := (Bool.and_eq_true_iff.mp t).2
  have off : Lens.window 2 &&& (stripe 4 ||| stripe 6) = 0 := by decide
  unfold seeAt at a
  simp only [Bool.or_eq_true,Physical.active,bne_iff_ne] at b
  bv_decide

private theorem universal (p : Valid F) (s : G ⊆ F) :
    (G.filter (fun g => !Triple.quiet (val g))).length +
    (G.filter (Joint.used (stage F) 5)).length + (G.filter twoSet).length +
    (G.filter quiet46).length + (G.filter foreignOnly2).length ≤ G.length := by
  induction G with
  | nil => simp
  | cons g G ih =>
    have t := ih (List.cons_subset.mp s).2
    have a := stage5 (g:=g) p
    have b := local2 (g:=g)
    have c : foreignOnly2 g → Triple.quiet (val g) ∧ ¬quiet46 g := by
      intro v
      simp [foreignOnly2] at v
      simp [quiet46,v.1.1.1.1,v.1.1.2,v.1.2]
    have d : quiet46 g → Triple.quiet (val g) := fun k => (Bool.and_eq_true_iff.mp k).1
    simp only [List.filter_cons,List.length_cons,Bool.not_eq_true']
    grind only [List.length_cons]

/-- These charges use disjoint gate sets regardless of which routes are clean. -/
theorem totalBillSplit (p : Valid F) :
    12 + Exterior.visible F + Joint.paid F 5 + (F.filter pure2).length +
    (F.filter (extra false)).length + (F.filter loc6).length +
    (F.filter foreign6).length + (F.filter foreignOnly2).length ≤ F.length := by
  have := universal p (List.Subset.refl F)
  have := twoRows p
  have := rows46 p
  unfold Exterior.visible Joint.paid
  omega

theorem totalBillCount (p : Valid F) :
    12 + Exterior.visible F + Joint.paid F 5 + (F.filter pure2).length +
    (F.filter (extra false)).length + (F.filter loc6).length +
    (F.filter foreign6).length ≤ F.length := by
  have := totalBillSplit p
  omega

theorem totalBill (p : Valid F) :
    12 + Exterior.visible F + Joint.paid F 5 + (F.filter pure2).length +
    (F.filter (extra false)).length + (F.filter loc6).length ≤ F.length := by
  have := totalBillCount p
  omega

theorem totalBillExtra (p : Valid F) (m : g ∈ F) (q : Triple.quiet (val g))
    (a : Physical.active 6 g) (d : ¬Physical.active 4 g) (n : seeAt 6 (val g) ≠ val g) :
    12 + Exterior.visible F + Joint.paid F 5 + (F.filter pure2).length +
    (F.filter (extra false)).length + (F.filter loc6).length + 1 ≤ F.length := by
  have hit : g ∈ F.filter foreign6 := List.mem_filter.mpr ⟨m,by simp [foreign6,q,a,d,n]⟩
  have := List.length_pos_of_mem hit
  have := totalBillCount p
  omega

/-- A nonlocal second-window signal missed by stripe four might be
charged on stripe six. Count the union to avoid charging it twice. -/
private theorem other (m : g ∈ F) (q : Triple.quiet (val g))
    (a : val g &&& TwoHoles.in12 ≠ 0) (d : ¬Physical.active 4 g)
    (n : seeAt 2 (val g) ≠ val g) :
    g ∈ F.filter foreign6 ++ F.filter foreignOnly2 := by
  by_cases t : Physical.active 6 g
  · have e : seeAt 6 (val g) ≠ val g := by
      have off : Lens.window 6 &&& TwoHoles.in12 = 0 := by decide
      unfold seeAt
      bv_decide
    exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨m,by simp [foreign6,q,t,d,e]⟩))
  exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨m,by simp [foreignOnly2,q,d,t,n];exact a⟩))

theorem totalBillExtra2 (p : Valid F) (m : g ∈ F) (q : Triple.quiet (val g))
    (a : val g &&& TwoHoles.in12 ≠ 0) (d : ¬Physical.active 4 g)
    (n : seeAt 2 (val g) ≠ val g) :
    12 + Exterior.visible F + Joint.paid F 5 + (F.filter pure2).length +
    (F.filter (extra false)).length + (F.filter loc6).length + 1 ≤ F.length := by
  have hit := List.length_pos_of_mem (other m q a d n)
  rw [List.length_append] at hit
  have := totalBillSplit p
  omega

theorem totalBillExtraBoth (p : Valid F) (m : g ∈ F) (q : Triple.quiet (val g))
    (a : val g &&& TwoHoles.in12 ≠ 0) (d : ¬Physical.active 4 g)
    (n : seeAt 2 (val g) ≠ val g) (u : h ∈ F) (v : foreign6 h) (ne : g ≠ h) :
    12 + Exterior.visible F + Joint.paid F 5 + (F.filter pure2).length +
    (F.filter (extra false)).length + (F.filter loc6).length + 2 ≤ F.length := by
  have sub : [g,h] ⊆ F.filter foreign6 ++ F.filter foreignOnly2 :=
    List.cons_subset.mpr ⟨other m q a d n,List.cons_subset.mpr
      ⟨List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨u,v⟩)),List.nil_subset _⟩⟩
  have hit := subLen (by simp [ne]) sub
  rw [List.length_append,show [g,h].length = 2 by rfl] at hit
  have := totalBillSplit p
  omega

end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
