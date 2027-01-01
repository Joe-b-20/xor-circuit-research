import RouteFirst
import RouteThird
import RouteCombined
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 4400000
set_option maxRecDepth 11000
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
noncomputable section
open Classical
theorem baseCost (p : Valid F) :
    83 + unused F + (positions.map (delta F)).sum ≤ kept F + (positions.map (size F)).sum := by
  have sums (s : List Nat) (v : s ⊆ positions) :
      (s.map billAt).sum + (s.map (delta F)).sum = (s.map (feeAt (stage F))).sum +
        (s.map (size F)).sum + 4*s.length := by
    induction s with
    | nil => simp
    | cons j s ih =>
      obtain ⟨a,c⟩ := List.cons_subset.mp v
      have l := atLeast p a
      have k := ih c
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [delta];omega
  have w := sums positions (List.Subset.refl _)
  rw [show (positions.map billAt).sum = 115 by native_decide,show positions.length = 8 by decide] at w
  have k : (positions.map (feeAt (stage F))).sum ≤ kept F :=
    Nat.le_trans (feesAt _) (stageInfo p.fr).2.2.2.2
  change 83 + (kept F - (positions.map (feeAt (stage F))).sum) + _ ≤ kept F + (positions.map (size F)).sum
  omega

def toll (F : List Gate) (i : Nat) := Joint.margin F i + delta F i
def W (F : List Gate) (i : Nat) := book i (stage F)
def near (F : List Gate) (i : Nat) := W F i ∈ Back.nearSet

theorem exactMargin (p : Valid F) (s : i ∈ positions) (n : Joint.margin F i = 0) :
    Joint.fee (stage F) i = cost (W F i) := by
  have fr := p.fr
  have b : bill i (stage F) ≤ Joint.paid F i := by
    clear p n
    induction F with
    | nil =>
      have a : ∀ k ∈ positions, bill k (stage []) = 0 := by native_decide
      rw [a _ s];exact Nat.zero_le _
    | cons g F ih =>
      have q := ih fr.2
      rw [stepCount fr s,stage]
      split
      next a =>
        have c := Bool.and_eq_true_iff.mp a
        have v := tick (g:=g) (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp c.1).2)
          (List.contains_iff_mem.mp c.2) i
        omega
      exact q
  have u : Joint.fee (stage F) i ≤ bill i (stage F) := by
    obtain ⟨_,_,c,_,_,_,d,e,_⟩ := budgets (book i (stage F))
    unfold Joint.fee bill;split <;> split <;> omega
  change _ = bill i (stage F)
  unfold Joint.margin at n
  omega

theorem sumToll (p : Valid F) : 83 + (positions.map (toll F)).sum ≤ kept F + (positions.map (size F)).sum := by
  have fr := p.fr
  have a : (positions.map (feeAt (stage F))).sum = (positions.map (Joint.fee (stage F))).sum :=
    rotate (fun i => L (if dropHigh i then Kind.first else Kind.diag) (book i (stage F)))
      (fun i => L (if freePos i then Kind.start else Kind.step) (book i (stage F)))
  have b : ∀ T : List Nat, T ⊆ positions → (T.map (Joint.margin F)).sum +
      (T.map (Joint.fee (stage F))).sum = (T.map (Joint.paid F)).sum := by
    intro T
    induction T with
    | nil => simp
    | cons i T ih =>
      intro v
      obtain ⟨s,u⟩ := List.cons_subset.mp v
      have q := pricePaid fr s;have l := ih u
      simp only [List.map_cons,List.sum_cons];rw [Joint.margin];omega
  have e := b positions (List.Subset.refl _)
  have v := paidSum fr
  have r : (positions.map (Joint.margin F)).sum ≤ unused F := by
    change _ ≤ kept F - (positions.map (feeAt (stage F))).sum
    omega
  have d := baseCost p
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at r d ⊢
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,toll] at r d ⊢
  omega

theorem headCap (p : Valid F) :
    area (ground F) F + L Kind.step (W F 7) ≤ 10 + toll F 0 := by
  have b := areaBound p
  have a : area (stage F) F = Joint.paid F 0 := rfl
  have l := pricePaid p.fr (i:=0) (by decide)
  rw [toll,Joint.margin,delta,show billAt 0 = 14 by decide]
  rw [Joint.fee,if_neg (by decide),if_pos (by decide),(budgets _).2.2.1,Nat.add_zero] at l ⊢
  rw [feeAt,if_neg (by decide),if_neg (by decide),show prev 0 = 7 by decide,W];omega

theorem middleCap (p : Valid F) :
    (F.filter (active3 F)).length + (F.filter (join3 F)).length + L Kind.step (W F 2)
      ≤ 13 + toll F 3 := by
  have b : (F.filter (active3 F)).length + (F.filter (join3 F)).length ≤ area3 F + size F 3 := together p F (List.Subset.refl _)
  have a : area3 F = Joint.paid F 3 := rfl
  have l := pricePaid p.fr (i:=3) (by decide)
  rw [toll,Joint.margin,delta,show billAt 3 = 17 by decide]
  rw [Joint.fee,if_neg (by decide),if_pos (by decide),(budgets _).2.2.1,Nat.add_zero] at l ⊢
  rw [feeAt,if_neg (by decide),if_neg (by decide),show prev 3 = 2 by decide,W];omega

theorem leftBill (p : Valid F) (b : delta F 1 ≤ 1) (t : delta F 1 = 0 ∨ near F 1) :
    2 + L Kind.step (W F 7) ≤ toll F 0 + delta F 1 := by
  obtain ⟨c,z⟩ := setup p
  have a := headCap p
  by_cases k : delta F 1 = 0
  · have i := Twelve.twelve p.ok.1 c List.filter_sublist.subset z (hasBasis p k)
    omega
  obtain ⟨Q,w,o,v⟩ := insideRun p (j:=1) (by decide)
  let J := (0 : Mask)::((pool F).filter (usedAt F 1))
  have per : Permits (stage F) J 1 := by
    have d := (boxInfo (stage F) 1 F).2.1
    rw [if_pos (by decide)] at d
    intro x m
    rcases List.mem_cons.mp m with rfl|s
    · exact .inr (by decide)
    exact d _ (List.mem_filter.mp s).1
  have allow : ∀ x ∈ J, nib 1 x = 0 → x = 0 ∨ x ∈ ground F := by
    intro x m zero
    rcases List.mem_cons.mp m with e|s
    · exact .inl e
    obtain ⟨b,d⟩ := List.mem_filter.mp s
    refine .inr (List.mem_filter.mpr ⟨(poolFacts p.fr).2.1 b,?_⟩)
    exact borrowed (i:=0) (.inl rfl) b d
  have l := Right.firstCap (stage F) 1 (.inl rfl) (size F 1) b
  have i := Right.takes11 p.ok.1 c List.filter_sublist.subset z (stageInfo p.fr).2.2.1 per
    allow (t.resolve_left k) w o (by omega)
  omega

theorem rightBill (p : Valid F) (b : delta F 4 ≤ 1) (t : delta F 4 = 0 ∨ near F 4) :
    2 + L Kind.step (W F 2) + (F.filter (join3 F)).length ≤ toll F 3 + delta F 4 + 3 := by
  have a := middleCap p
  by_cases k : delta F 4 = 0
  · have i := twelveThird p k;omega
  have i := rightThird p b (t.resolve_left k)
  omega
theorem exactMiddle (p : Valid F) (b : delta F 4 ≤ 1) (t : delta F 4 = 0 ∨ near F 4)
    (r : toll F 3 + delta F 4 ≤ 2) :
    (F.filter (active3 F)).length + (F.filter (join3 F)).length = area3 F + size F 3 := by
  have k : (F.filter (active3 F)).length + (F.filter (join3 F)).length ≤
      area3 F + size F 3 := together p F (List.Subset.refl _)
  have cap : area3 F + size F 3 ≤ 13 + toll F 3 := by
    have a : area3 F = Joint.paid F 3 := rfl
    have l := pricePaid p.fr (i:=3) (by decide)
    rw [toll,Joint.margin,delta,show billAt 3 = 17 by decide]
    rw [Joint.fee,if_neg (by decide),if_pos (by decide),(budgets _).2.2.1,Nat.add_zero] at l ⊢
    rw [feeAt,if_neg (by decide),if_neg (by decide),show prev 3 = 2 by decide];omega
  have y := triple p
  by_cases v : delta F 4 = 0
  · have := twelveThird p v;omega
  have := rightThird p b (t.resolve_left v)
  omega

end
end MC.Cut.Strip.Routes
