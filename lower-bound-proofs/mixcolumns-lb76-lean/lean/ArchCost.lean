import RelayResult
namespace MC.Cut.Strip.Bundle
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat} {x : Mask} {G H : List Gate} {I J : Word}
theorem endStep (p : Valid F) (l : W F 1=0) (m : W F 2=0) : 2 ≤ toll F 2 := by
  obtain ⟨r,⟨k⟩⟩ := fullRun p (i:=2) (by decide) (by decide)
  change Back.Data (W F 2) (W F 1) (W F 7) r (size F 2) 0 at k
  rw [m,l] at k
  have e := k.ae
  have b := k.be
  have s := k.size
  have y := (Back.rights r).1
  rw [show Back.X .endA 0=0 by native_decide] at e
  rw [show Back.X .endB 0=0 by native_decide] at b
  unfold toll delta
  rw [show billAt 2 = 14 by decide]
  omega

theorem entryPrice {G : List Gate} (fr : Fresh G) (s : i ∈ positions) :
    cost (book i (stage G)) ≤ Joint.paid G i := by
  have b : bill i (stage G) ≤ Joint.paid G i := by
    induction G with
    | nil =>
      have a : ∀ k ∈ positions, bill k (stage []) = 0 := by native_decide
      rw [a _ s];exact Nat.zero_le _
    | cons g G ih =>
      have q := ih fr.2
      rw [stepCount fr s,stage]
      split
      next a =>
        have c := Bool.and_eq_true_iff.mp a
        have v := tick (g:=g) (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp c.1).2)
          (List.contains_iff_mem.mp c.2) i
        omega
      exact q
  exact b

theorem nextStep (p : Valid F) (m : W F 2=0) : 2 ≤ toll F 3 := by
  obtain ⟨r,⟨k⟩⟩ := fullRun p (i:=3) (by decide) (by decide)
  change Back.Data (W F 3) (W F 2) (W F 7) r (size F 3) (Back.feeExtra 3) at k
  rw [m] at k
  have e := k.ae
  have b := k.be
  have c := k.cf
  change 3 ≤ k.c at c
  have s := k.size
  have y := (Back.rights r).1
  have x := (Back.lefts (W F 3)).1
  rw [show Back.X .endB 0=0 by native_decide] at b
  have w : cost (W F 3) ≤ Joint.paid F.root 3 := entryPrice p.fr (by decide)
  have n : (circuit3 F).length = Joint.paid F.root 3 + size F 3 := by
    rw [circuit3,List.length_append,Nat.add_comm];rfl
  have h := len3 p
  omega

theorem cost89missing (p : Valid F) (l : W F 1=0) (m : W F 2=0) :
    89 ≤ kept F.root + (positions.map (size F)).sum := by
  have u := endStep p l m
  have y := nextStep p m
  have z : 3 ≤ toll F 3 + delta F 4 := by
    apply Nat.le_of_not_gt;intro g
    have j := (mid p (automatic p (.inl (by omega)))).2.2 (.inl (by omega))
    rw [m] at j
    exact (show ¬Zones.feeds 0 by native_decide) j
  have a := (endsPositive p).1
  have n := splitBound p
  have h1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have h4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  unfold leftSide rightSide at n
  omega

end
end MC.Cut.Strip.Bundle
