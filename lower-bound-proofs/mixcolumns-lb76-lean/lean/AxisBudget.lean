import SevenPairs
import SevenLarge
import LowRank

namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {i j : Nat}

/-- Two mixed wires with different coordinates on the specified axis. -/
def AxisPair (F : List Gate) (i j : Nat) : Prop :=
  ∃ x ∈ wires F, nib i x ≠ 0 ∧ nib j x ≠ 0 ∧
    ∃ y ∈ wires F, nib i y ≠ 0 ∧ nib j y ≠ 0 ∧ nib i x ≠ nib i y

private theorem ownBudget (p : Valid F) (s : Triple.Pair i j) :
    (activeList F j).length + (F.filter (own j)).length + 8 ≤
      (F.filter Triple.live).length := by
  have le (L : List Gate) :
      (L.filter (fun g => Triple.live g && nib j (val g) != 0)).length +
      (L.filter (own j)).length + (L.filter (sideTerminal i j)).length ≤
      (L.filter Triple.live).length := by
    induction L with
    | nil => exact Nat.le_refl _
    | cons g L ih =>
      have a : own j g → Triple.live g ∧ nib j (val g) = 0 ∧ ¬ Triple.terminal g := by
        simp [own,Triple.helper] <;> grind
      have b : sideTerminal i j g → Triple.live g ∧ nib j (val g) = 0 ∧ Triple.terminal g := by
        rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [sideTerminal,Triple.terminal] <;> grind
      have c : (Triple.live g && nib j (val g) != 0) → Triple.live g ∧ nib j (val g) ≠ 0 := by simp
      rw [List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  have := sideTerminalEight p s
  have := le F
  unfold activeList
  omega

/-- The rank of the transfer signals reduces the active budget on the opposite axis. -/
theorem oppositeAtRank (p : Valid F) (s : Triple.Pair i j) (r : Nat)
    (rank : ∀ V : List Nib, (∀ x ∈ wires F, nib j x ≠ 0 → nib i x ∈ nibSums V) →
      r ≤ V.length)
    (n : (F.filter Triple.live).length ≤ 21 + (F.filter (own j)).length + r) :
    5 ≤ (P F j i).length := by
  obtain ⟨L,b,ind,cover⟩ := basisNib (transfers F j) (signal i j)
  have sub := b.subset
  have nd : L.Nodup := (((gatesND p.fr).filter _).filter _).sublist b
  have bill := rank (L.map (signal i j)) (fun _ m z => coversAll p s cover m z)
  have cap : (activeList F j).length ≤ 13 + L.length := by
    rw [List.length_map] at bill
    have := ownBudget p s
    omega
  apply triangleFive p s
  obtain ⟨K,f,H,v⟩ := viewOf p s sub ind nd cap
  intro g m z u w
  have sep {x : Mask} (r : x ∈ wires F) (d : nib j x ≠ 0)
      (all : ∀ b ∈ L.map (signal i j), nibChi (L.map (signal i j)) b (nib i x) = false) :
      nib i x = 0 := by
    apply Classical.byContradiction; intro n
    obtain ⟨b,mb,t⟩ := nibChiExists ind (coversAll p s cover r d) n
    rw [all b mb] at t
    contradiction
  have marks (b : Nib) (mb : b ∈ L.map (signal i j)) :=
    markedZero p s v sub ind nd cap cover mb g m z u w
  exact ⟨sep (tailVal (List.mem_map_of_mem m)) z (fun b r => (marks b r).1),
    sep (Flow.parents p m).1 u (fun b r => (marks b r).2.1),
    sep (Flow.parents p m).2 w (fun b r => (marks b r).2.2)⟩

theorem twoSignals (h : AxisPair F i j) (V : List Nib)
    (k : ∀ x ∈ wires F, nib j x ≠ 0 → nib i x ∈ nibSums V) : 2 ≤ V.length := by
  obtain ⟨x,m,a,b,y,n,c,d,e⟩ := h
  have u := k _ m b
  have v := k _ n d
  match V with
  | [] => exact (a (by simpa [nibSums] using u)).elim
  | [z] =>
    have t : ∀ a c : Nib, c ∈ nibSums [a] → c ≠ 0 → c = a := by native_decide
    exact (e ((t _ _ u a).trans (t _ _ v c).symm)).elim
  | _::_::_ => simp

theorem ownAtLive (p : Valid F) (s : Triple.Pair i j) (m : 2 ≤ (M F i j).length) :
    (F.filter (own j)).length + 23 ≤ (F.filter Triple.live).length := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨g,v⟩ := List.exists_mem_of_length_pos (show 0 < (M F i j).length by omega)
  obtain ⟨u,w⟩ := List.mem_filter.mp v
  have a := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp w).1).2
  have b := bne_iff_ne.mp (Bool.and_eq_true_iff.mp w).2
  have t : Triple.Pair j i := s.symm.imp And.symm And.symm
  have q := oppositeAtRank p s 1 (by
    intro V h
    have v := h _ (tailVal (List.mem_map_of_mem u)) b
    match V with
    | [] => exact (a (by simpa [nibSums] using v)).elim
    | _::_ => simp) (by omega)
  rw [P,List.length_map] at q
  have := pureLeOwn t F
  have := size F s
  have := Triple.sixteen p
  have := Triple.extraCost F
  omega

theorem pureAt28 (p : Valid F) (s : Triple.Pair i j) (n : (F.filter Triple.live).length ≤ 28)
    (m : 2 ≤ (M F 0 3).length) : (P F i j).length ≤ 5 := by
  have m' : 2 ≤ (M F i j).length := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact m
    rw [swapMixed]
    exact m
  have := ownAtLive p s m'
  have := pureLeOwn s F
  rw [P,List.length_map]
  omega
end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
