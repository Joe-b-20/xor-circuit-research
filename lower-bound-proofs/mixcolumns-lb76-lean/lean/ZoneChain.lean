import ZoneToll
namespace MC.Cut.Strip.Zones
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
open Kind Back Back.Edge

theorem finiteStep : ∀ x : Dict, (L Kind.first x + L Kind.step x = cost x ∨
    L Kind.diag x + L Kind.step x = cost x) →
    (L Kind.step x + 2 ≤ X innerB x ∨ L Kind.step x + 2 ≤ X endB x) →
    x ∈ nearSet := by native_decide

theorem feedStep : ∀ x : Dict, L Kind.diag x + L Kind.step x = cost x →
    L Kind.step x = 0 → feeds x → x ∈ nearSet := by
  intro x a b d
  exact feedNear x d b (by omega)

theorem ordinary (p : Local F) (m : i ∈ positions) (a : ¬dropHigh i) (b : ¬freePos i)
    (n : toll F i = 0) : L Kind.diag (W F i) + L Kind.step (W F i) = cost (W F i) := by
  have h := exactMargin p m (by unfold toll at n;omega)
  rw [Joint.fee,if_neg a,if_neg b] at h;exact h

theorem preceding (p : Local F) (m : i ∈ positions) (a : ¬dropHigh i)
    (s : prev i ∈ positions) (b : ¬freePos (prev i))
    (n : toll F i = 0) (d : Joint.margin F (prev i) = 0)
    (v : freePos i ∨ near F i) : near F (prev i) := by
  have e := exactMargin p s d
  rw [Joint.fee,if_neg b] at e
  have t : size F i + 4 + L Kind.diag (W F i) + L Kind.step (W F (prev i)) ≤
      14 + feeExtra i := by
    rw [toll,delta,feeAt,if_neg a,if_neg b,billAt,if_neg a] at n
    unfold needed at n;unfold feeExtra W;omega
  obtain ⟨r,⟨k⟩⟩ := fullRun p m a
  change Data (W F i) (W F (prev i)) (W F 7) _ _ _ at k
  apply finiteStep
  · split at e
    · exact .inl e
    exact .inr e
  have c := k.cf;have y := k.size
  rcases v with f|l
  · have hc := exactMargin p m (by unfold toll at n;omega)
    rw [Joint.fee,if_neg a,if_pos f,(budgets _).2.2.1,Nat.add_zero] at hc
    change L Kind.diag (W F i) = cost (W F i) at hc
    have h1 := (lefts (W F i)).1;have h2 := (rights r).1
    have h3 := k.ae;have h4 := k.be
    right;omega
  have h1 := (classify (W F i)).2.2 l;have h2 := (rights r).2.1
  have h3 := k.ai;have h4 := k.bi
  left;omega


theorem down1 (p : Local F) (z : toll F 2 = 0) (y : Joint.margin F 1 = 0)
    (m : near F 2) : near F 1 :=
  preceding p (i:=2) (by decide) (by decide) (by decide) (by decide) z y (.inr m)

theorem down4 (p : Local F) (z : toll F 7 = 0) (y : toll F 6 = 0) (x : toll F 5 = 0)
    (v : Joint.margin F 4 = 0) (m : near F 7) : near F 4 := by
  have e : near F 6 := preceding p (i:=7) (by decide) (by decide) (by decide) (by decide)
    z (by unfold toll at y;rw [show prev 7 = 6 by decide];omega) (.inr m)
  have h : near F 5 := preceding p (i:=6) (by decide) (by decide) (by decide) (by decide)
    y (by unfold toll at x;rw [show prev 6 = 5 by decide];omega) (.inr e)
  exact preceding p (i:=5) (by decide) (by decide) (by decide) (by decide) x v (.inr h)
end MC.Cut.Strip.Zones
