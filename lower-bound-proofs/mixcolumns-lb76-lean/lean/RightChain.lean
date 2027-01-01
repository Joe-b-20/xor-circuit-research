import JointResult
namespace MC.Cut.Strip.Right
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Back Kind Back.Edge
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
variable {F : List Gate} {i : Nat} {q : Nat → Nat}

theorem paidExactly (fr : Fresh F) (u : unused F = 0) :
    ∀ i ∈ positions, Joint.fee (stage F) i = bill i (stage F) := by
  apply exactAt
  · intro i _
    obtain ⟨_,_,c,_,_,_,d,e,_⟩ := budgets (book i (stage F))
    unfold Joint.fee bill;split <;> split <;> omega
  have a : (positions.map (feeAt (stage F))).sum = (positions.map (Joint.fee (stage F))).sum :=
    rotate (fun i => L (if dropHigh i then Kind.first else Kind.diag) (book i (stage F)))
      (fun i => L (if freePos i then Kind.start else Kind.step) (book i (stage F)))
  have y := (stageInfo fr).2.2.2.2
  change total (stage F) ≤ kept F at y
  change total (stage F) ≤ _
  change kept F - _ = 0 at u
  omega

theorem shortList : ∀ s : Dict,
    L Kind.first s + L Kind.step s = cost s →
    L Kind.step s + 2 ≤ X innerB s → s ∈ nearSet := by native_decide

theorem reach (fr : Fresh F) (u : unused F = 0)
    (g : ∀ i, i = 2 ∨ i = 3 → Full (fun j => book j (stage F)) i (q i))
    (y : feeAt (stage F) 2 + q 2 + 4 ≤ billAt 2)
    (z : feeAt (stage F) 3 + q 3 + 4 ≤ billAt 3) : book 1 (stage F) ∈ nearSet := by
  have e := paidExactly fr u
  have a := e 1 (by decide)
  have b := e 2 (by decide)
  have c := e 3 (by decide)
  rw [Joint.fee,if_pos (by decide),if_neg (by decide),bill] at a
  rw [Joint.fee,if_neg (by decide),if_neg (by decide),bill] at b
  rw [Joint.fee,if_neg (by decide),if_pos (by decide),(budgets _).2.2.1,Nat.add_zero,bill] at c
  rw [feeAt,if_neg (by decide),if_neg (by decide),show prev 2 = 1 by decide, show billAt 2 = 14 by decide] at y
  rw [feeAt,if_neg (by decide),if_neg (by decide),show prev 3 = 2 by decide, show billAt 3 = 17 by decide] at z
  obtain ⟨r,⟨d⟩⟩ := g 3 (.inr rfl)
  change Data (book 3 (stage F)) (book 2 (stage F)) _ _ _ 3 at d
  have w := Back.base d
  have t := last d (by unfold Equal Back.gap;omega) c
  obtain ⟨s,⟨k⟩⟩ := g 2 (.inl rfl)
  change Data (book 2 (stage F)) (book 1 (stage F)) _ _ _ 0 at k
  apply shortList _ a
  have l := (classify _).2.2 t
  have v := (rights s).2.1
  have h := k.ai;have i := k.bi;have j := k.size
  omega
end MC.Cut.Strip.Right
