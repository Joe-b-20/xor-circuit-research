import BundleLeft
namespace MC.Cut.Strip.Bundle
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat} {x : Mask} {G H : List Gate} {I J : Word}
open Kind Back Back.Edge
open Zones (finiteStep feedStep)
theorem ordinary (p : Valid F) (m : i ∈ positions) (a : ¬dropHigh i) (b : ¬freePos i)
    (n : toll F i = 0) : L Kind.diag (W F i) + L Kind.step (W F i) = cost (W F i) := by
  have h := exactMargin p m (by unfold toll at n;omega)
  rw [Joint.fee,if_neg a,if_neg b] at h;exact h

theorem preceding (p : Valid F) (m : i ∈ positions) (a : ¬dropHigh i)
    (s : prev i ∈ positions) (b : ¬freePos (prev i))
    (n : toll F i = 0) (d : Joint.margin F.root (prev i) = 0)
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


theorem down1 (p : Valid F) (z : toll F 2 = 0) (y : Joint.margin F.root 1 = 0)
    (m : near F 2) : near F 1 :=
  preceding p (i:=2) (by decide) (by decide) (by decide) (by decide) z y (.inr m)

theorem down4 (p : Valid F) (z : toll F 7 = 0) (y : toll F 6 = 0) (x : toll F 5 = 0)
    (v : Joint.margin F.root 4 = 0) (m : near F 7) : near F 4 := by
  have e : near F 6 := preceding p (i:=7) (by decide) (by decide) (by decide) (by decide)
    z (by unfold toll at y;rw [show prev 7 = 6 by decide];omega) (.inr m)
  have h : near F 5 := preceding p (i:=6) (by decide) (by decide) (by decide) (by decide)
    y (by unfold toll at x;rw [show prev 6 = 5 by decide];omega) (.inr e)
  exact preceding p (i:=5) (by decide) (by decide) (by decide) (by decide) x v (.inr h)
def leftSide (F : Plan) := toll F 0 + toll F 1 + toll F 2
def rightSide (F : Plan) := toll F 3 + toll F 4 + toll F 5 + toll F 6 + toll F 7

theorem atZero (p : Valid F) (a : toll F 0 = 0) (b : toll F 7 = 0) : near F 7 :=
  preceding p (i:=0) (by decide) (by decide) (by decide) (by decide) a
    (by rw [show prev 0 = 7 by decide];unfold toll at b;omega) (.inl (by decide))

theorem atThree (p : Valid F) (a : toll F 3 = 0) (b : toll F 2 = 0) : near F 2 :=
  preceding p (i:=3) (by decide) (by decide) (by decide) (by decide) a
    (by rw [show prev 3 = 2 by decide];unfold toll at b;omega) (.inl (by decide))

theorem splitBound (p : Valid F) : 83 + leftSide F + rightSide F ≤ kept F.root + (positions.map (size F)).sum := by
  have h := sumToll p
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at h ⊢
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h ⊢
  unfold leftSide rightSide;omega

theorem freeStep (p : Valid F) (m : i ∈ positions) (a : ¬dropHigh i) (f : ¬freePos i)
    (s : prev i ∈ positions) (b : ¬freePos (prev i))
    (n : toll F i = 0) (d : Joint.margin F.root (prev i) = 0)
    (v : L Kind.step (W F i) = 0) : near F (prev i) := by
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
  have hc := ordinary p m a f n
  have h1 := (lefts (W F i)).1;have h2 := (rights r).1
  have h3 := k.ae;have h4 := k.be
  right;omega

def totalTail (F : Plan) := Joint.margin F.root 4 + toll F 5 + toll F 6 + toll F 7

theorem cheapTail (p : Valid F) (t : totalTail F = 0) (v : L Kind.step (W F 7) = 0) :
    near F 4 := by
  unfold totalTail at t
  have a : near F 6 := freeStep p (i:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
    (by rw [show prev 7 = 6 by decide];unfold toll at t;omega) v
  have h : near F 5 := preceding p (i:=6) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by rw [show prev 6 = 5 by decide];unfold toll at t;omega) (.inr a)
  exact preceding p (i:=5) (by decide) (by decide) (by decide) (by decide) (by omega)
    (by rw [show prev 5 = 4 by decide];omega) (.inr h)

theorem highBasis (p : Valid F) (zero : delta F 3 = 0) :
    Zones.feeds (book 7 (stage F.root)) := by
  obtain ⟨w,o⟩ := simpleRun p (i:=3) (by decide) (by decide)
  have b := Zones.feedPrice (j:=3) (by decide) (purePlus p.fr) w o (Nat.le_refl _)
    (by decide) (by
      rw [delta,show billAt 3 = 17 by decide,feeAt,if_neg (by decide),if_neg (by decide),size] at zero
      rw [bookUnit,bookUnit];omega)
  rw [bookUnit] at b
  exact b
theorem smallLeft (p : Valid F) (a : leftSide F = 1) :
    toll F 0 = 0 ∧ toll F 2 = 0 ∧ delta F 1 = 1 ∧ ¬near F 2 ∧ 0 < toll F 3 := by
  have b : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  unfold leftSide at a
  have l : delta F 1 = 1 := by
    by_cases v : delta F 1 = 0
    · have := leftBill p (by omega) (.inl v);omega
    omega
  have n : ¬near F 2 := by
    intro m
    have := leftBill p (by omega) (.inr (down1 p (by omega) (by omega) m))
    omega
  exact ⟨by omega, by omega,l,n,Nat.lt_of_not_ge fun h => n (atThree p (by omega) (by omega))⟩

theorem cheapSeven (p : Valid F) (a : leftSide F ≤ 2) (e : toll F 3 = 0) (z : toll F 7 = 0) :
    near F 7 := by
  by_cases y : toll F 0 = 0
  · exact atZero p y z
  have b : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have b3 : toll F 3 = Joint.margin F.root 3 + delta F 3 := rfl
  unfold leftSide at a
  have q : delta F 1 = 0 ∨ near F 1 := by
    by_cases s : delta F 1 = 0
    · exact .inl s
    exact .inr (down1 p (by omega) (by omega) (atThree p e (by omega)))
  have k := leftBill p (by omega) q
  exact Zones.feedStep _ (ordinary p (i:=7) (by decide) (by decide) (by decide) z)
    (by omega) (highBasis p (by omega))

theorem tailFour (p : Valid F) (z : totalTail F = 0) (m : near F 7) : near F 4 := by
  unfold totalTail at z
  exact down4 p (by omega) (by omega) (by omega) (by omega) m


end
end MC.Cut.Strip.Bundle
