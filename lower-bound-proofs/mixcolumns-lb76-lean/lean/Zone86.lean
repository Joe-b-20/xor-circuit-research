import ZoneTwelve
namespace MC.Cut.Strip.Zones
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}

theorem pairStronger (p : Local F)
    (t : delta F 1 = 0 ∨ book 1 (stage F) ∈ Back.nearSet) :
    2 ≤ margin F 0 + 0 + delta F 0 + delta F 1 := by
  obtain ⟨c,z⟩ := setup p
  have a := areaBound p
  have y := (margins p.fr).2.1
  rw [delta,show billAt 0 = 14 by decide]
  by_cases k : delta F 1 = 0
  · have i := Twelve.twelve p.ok.1 c List.filter_sublist.subset z (hasBasis p k)
    omega
  by_cases j : delta F 1 ≤ 1
  · obtain ⟨Q,w,o,v⟩ := insideRun p (j:=1) (by decide)
    let J := (0 : Mask)::((pool F).filter (insideZone 1))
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
      apply beq_iff_eq.mpr
      have f := beq_iff_eq.mp d
      rw [show footprint 1 = 0x83838383 by decide] at f
      rw [show footprint 0 = 0x81818181 by decide]
      unfold nib at zero;bv_decide
    have l := Right.firstCap (stage F) 1 (.inl rfl) (size F 1) j
    have i := Right.takes11 p.ok.1 c List.filter_sublist.subset z (stageInfo p.fr).2.2.1 per
      allow (t.resolve_left k) w o (by omega)
    omega
  omega

theorem fullRun (p : Local F) (m : i ∈ positions) (b : ¬dropHigh i) :
    Back.Full (fun j => book j (stage F)) i (size F i) := by
  obtain ⟨Q,w,o,l⟩ := groupRun p m
  have r := (boxInfo (stage F) i F).2.1
  rw [if_neg b] at r
  rw [r] at w o
  have d := Back.pack m (Back.purePlus p.fr) w o (Nat.le_of_eq l)
  simp only [Back.bookUnit] at d;exact d

theorem charge3 (p : Local F) : 3 ≤ unused F + (positions.map (delta F)).sum := by
  have v := Right.charge (q:=size F) p.fr 0 0
    (fun i s => fullRun p (by rcases s with rfl|rfl <;> decide)
      (by rcases s with rfl|rfl <;> decide))
    (delta F) (fun _ => rfl) (pairStronger p) (by
      intro _ z
      have a := twelveThird p z
      have b := triple p
      have d := together p
      have y := (margins p.fr).2.2
      rw [delta,show billAt 3 = 17 by decide]
      omega)
  simpa using v

theorem baseCost (p : Local F) :
    83 + unused F + (positions.map (delta F)).sum ≤ F.length := by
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
  have d := distinctCost p
  have k : (positions.map (feeAt (stage F))).sum ≤ kept F :=
    Nat.le_trans (feesAt _) (stageInfo p.fr).2.2.2.2
  change 83 + (kept F - (positions.map (feeAt (stage F))).sum) + _ ≤ F.length
  omega

theorem local86 (p : Local F) : 86 ≤ F.length := by
  have := baseCost p;have := charge3 p;omega

theorem closed86 (h : Computes G) (c : ClosedAt G) : 86 ≤ G.length := by
  obtain ⟨F,s,w,r,v⟩ := reduce h.1
  exact Nat.le_trans (local86 (F:=F) ⟨⟨w,fun x m => v (h.2 _ m)⟩,r,fun g m => c _ (s.subset m)⟩)
    s.length_le

#print axioms MC.Cut.Strip.Zones.closed86
end MC.Cut.Strip.Zones
