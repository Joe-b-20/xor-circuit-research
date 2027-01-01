import SpanCases
namespace MC.Cut.Strip.Bundle
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat} {x : Mask} {G H : List Gate} {I J : Word}
def storeZero (F : Plan) := 0::(inputs ++ ((stage F.root).filter fun x => x &&& stripe 0 == 0))
def circuitZero (F : Plan) := F.run 0 ++ F.root.filter (Joint.used (stage F.root) 0)
def availableZero (F : Plan) := (circuitZero F).map val ++ storeZero F
theorem seedZero (p : Valid F) :
    containsAll (storeZero F) (F.root.filter (Joint.used (stage F.root) 0)) ∧
    (0:Mask)::stage F.root ⊆ (F.root.filter (Joint.used (stage F.root) 0)).map val ++ storeZero F := by
  have mem (T : List Gate) (x : Mask) (m : x ∈ wires T) (h : x ∈ stage F.root) :
      x ∈ (T.filter (Joint.used (stage F.root) 0)).map val ++ storeZero F := by
    rcases List.mem_append.mp m with m|m
    · obtain ⟨g,u,rfl⟩ := List.mem_map.mp m
      by_cases a : val g &&& stripe 0 = 0
      · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr
          (List.mem_filter.mpr ⟨h,beq_iff_eq.mpr a⟩)))))
      exact List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_filter.mpr
        ⟨u,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr h,bne_iff_ne.mpr a⟩⟩)))
    exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl m))))
  constructor
  · suffices ∀ T : List Gate, T ⊆ F.root → wellFormed T →
        containsAll (storeZero F) (T.filter (Joint.used (stage F.root) 0)) from this _ (List.Subset.refl _) p.wf
    intro T
    induction T with
    | nil => exact fun _ _ => True.intro
    | cons g T ih =>
      intro s w
      obtain ⟨a,b⟩ := List.cons_subset.mp s
      obtain ⟨⟨l,r⟩,c⟩ := wf_cons.mp w
      rw [List.filter_cons];split
      next h =>
        obtain ⟨d,e⟩ := (stageInfo p.fr).2.2.2.1 g a (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).1)
        exact ⟨mem _ _ l d,mem _ _ r e,ih b c⟩
      exact ih b c
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · exact List.mem_append.mpr (.inr List.mem_cons_self)
  exact mem _ x ((stageInfo p.fr).2.1 m) m

theorem transferZero (p : Valid F) :
    (F.run 0).map val ++ (0::stage F.root) ⊆ availableZero F := by
  rw [availableZero,circuitZero,List.map_append,List.append_assoc]
  exact fun _ m => List.mem_append.mpr ((List.mem_append.mp m).imp_right (fun t => (seedZero p).2 t))

theorem runZero (p : Valid F) :
    containsAll (storeZero F) (circuitZero F) ∧ primary (col 0) ⊆ availableZero F := by
  obtain ⟨w,o⟩ := simpleRun p (i:=0) (by decide) (by decide)
  exact ⟨Supply.appendRun (seedZero p).1 (monoRun w (seedZero p).2),fun _ m => transferZero p (o m)⟩

theorem lenZero (p : Valid F) :
    (circuitZero F).length + L Kind.step (W F 7) ≤ 10 + toll F 0 := by
  have n : (circuitZero F).length = Joint.paid F.root 0 + size F 0 := by
    rw [circuitZero,List.length_append,Nat.add_comm];rfl
  have l := pricePaid p.fr (i:=0) (by decide)
  rw [toll,Joint.margin,delta,show billAt 0 = 14 by decide]
  rw [Joint.fee,if_neg (by decide),if_pos (by decide),(budgets _).2.2.1,Nat.add_zero] at l ⊢
  rw [feeAt,if_neg (by decide),if_neg (by decide),show prev 0 = 7 by decide,W];omega


theorem tollZero (p : Valid F) : L Kind.step (W F 7) ≤ toll F 0 := by
  obtain ⟨w,o⟩ := runZero p
  have b := lenZero p
  have d : ∀ x ∈ storeZero F, Pure x ∧ (x ∈ inputs ∨ x &&& stripe 0 = 0) := by
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨Back.purePlus p.fr _ List.mem_cons_self,.inr (by simp)⟩
    rcases List.mem_append.mp m with m|m
    · exact ⟨(stageInfo p.fr).2.2.1 _ ((stageInfo p.fr).1 m),.inl m⟩
    exact ⟨(stageInfo p.fr).2.2.1 _ (List.mem_filter.mp m).1,
      .inr (beq_iff_eq.mp (List.mem_filter.mp m).2)⟩
  have := Fold.tenAtZero w o d
  omega

theorem cost89seven (p : Valid F) (h : 3 + L Kind.diag (W F 7) ≤ cost (W F 7)) :
    89 ≤ totalCost F := by
  have s := tollZero p
  have l : cost (W F 7) ≤ Joint.paid F.root 7 := entryPrice p.fr (by decide)
  have x : Joint.margin F.root 7 =
      Joint.paid F.root 7 - (L Kind.diag (W F 7) + L Kind.step (W F 7)) := rfl
  have y := splitBound p
  change 83 + leftSide F + rightSide F ≤ totalCost F at y
  unfold leftSide rightSide at y
  have y1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have y4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have y7 : toll F 7 = Joint.margin F.root 7 + delta F 7 := rfl
  have R : 1 ≤ toll F 3 + delta F 4 := by
    by_cases j : delta F 4 = 0
    · have := (mid p (automatic p (.inl j))).1;omega
    omega
  apply Nat.le_of_not_gt;intro c
  have Z : delta F 1 ≠ 0 := by
    intro j;have := leftBill p (by omega) (.inl j);omega
  have j : delta F 4 ≠ 0 := by
    intro d;have := (mid p (automatic p (.inl d))).1;omega
  have m := down1 p (by omega) (by omega) (atThree p (by omega) (by omega))
  have := leftBill p (by omega) (.inr m);omega
end
end MC.Cut.Strip.Bundle
