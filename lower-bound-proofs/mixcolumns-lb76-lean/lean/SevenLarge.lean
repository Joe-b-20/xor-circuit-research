import ThreeMixedRank
import RankTwoFull
import SevenPairs
import AlignSeparation
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {i j : Nat}

/-- The transfer rank and the pure-helper count together cost at least six
    as soon as the side has at least two pure helpers and some mixed wire. -/
theorem sixWithRank (p : Valid F) (s : Triple.Pair i j) (m : 1 ≤ (M F i j).length)
    (u : 2 ≤ (P F i j).length)
    (V : List Nib) (cover : ∀ g ∈ M F i j, nib i (val g) ∈ nibSums V) :
    6 ≤ V.length + (P F i j).length := by
  by_cases a : (P F i j).length = 2
  · have := Slice.twoFull p s a V cover
    omega
  by_cases b : (P F i j).length = 3
  · have := threeMixedRank p s b V cover
    omega
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨g,mg⟩ := List.exists_mem_of_length_pos m
  have h := cover g mg
  have d := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (List.mem_filter.mp mg).2).1).2
  obtain ⟨x,rfl⟩ : ∃ x : Nib, V = [x] := by
    match V with
    | [] => exact (d (by simpa [nibSums] using h)).elim
    | [x] => exact ⟨x,rfl⟩
    | _::_::_ => simp only [List.length_cons] at small;omega
  have line (y : Mask) (w : y ∈ wires F) (e : nib i y ≠ 0) (f : nib j y ≠ 0) :
      nib i y = x := by
    obtain ⟨g,mg,_,r,_⟩ := fullMixed p s w e f
    have t : ∀ a c : Nib, c ∈ nibSums [a] → c ≠ 0 → c = a := by native_decide
    exact t _ _ (r ▸ cover g mg) e
  have q := pureFive p s (fun y m z d e f l r => (line y m e f).trans (line z d l r).symm)
  have w : (P F i j).length = (F.filter (pureHelper i j)).length := by simp only [P,List.length_map]
  simp only [List.length_singleton] at small
  omega

/-- At 27 live gates, the basis exchange argument applies opposite any
    side with at least two pure helpers. -/
theorem oppositeFive (p : Valid F) (s : Triple.Pair i j)
    (n : (F.filter Triple.live).length ≤ 27) (m : 1 ≤ (M F i j).length)
    (u : 2 ≤ (P F i j).length) : 5 ≤ (P F j i).length := by
  obtain ⟨L,b,ind,cover⟩ := basisNib (transfers F j) (signal i j)
  have sub := b.subset
  have nd : L.Nodup := (((gatesND p.fr).filter _).filter _).sublist b
  have bill := sixWithRank p s m u (L.map (signal i j)) (by
    intro g e
    obtain ⟨r,t⟩ := List.mem_filter.mp e
    exact coversAll p s cover (tailVal (List.mem_map_of_mem r))
      (bne_iff_ne.mp (Bool.and_eq_true_iff.mp t).2))
  have cap : (activeList F j).length ≤ 13 + L.length := by
    rw [List.length_map] at bill
    have := sideCost p s
    unfold activeList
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

/-- With at least two mixed helpers and only 27 live gates, each side
    has at most one pure helper. Two would force five on both sides. -/
theorem sevenLarge (p : Valid F) (n : (F.filter Triple.live).length ≤ 27)
    (m : 2 ≤ (M F 0 3).length) : (P F 0 3).length ≤ 1 ∧ (P F 3 0).length ≤ 1 := by
  have s : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  have t : Triple.Pair 3 0 := .inr ⟨rfl,rfl⟩
  have m' := m
  rw [swapMixed] at m'
  have a := oppositeFive p s n (by omega)
  have b := oppositeFive p t n (by omega)
  have := Triple.extraCost F
  have := Triple.sixteen p
  have := pureSize F s
  omega

#print axioms sevenLarge
end
end MC.Cut.Strip.Fold.Triad.TwoGap
