import CrossingCertificate
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear

theorem pureLeOwn (s : Triple.Pair i j) (L : List Gate) :
    (L.filter (pureHelper i j)).length ≤ (L.filter (own j)).length := by
  have si : i = 0 ∨ i = 3 := s.imp And.left And.left
  induction L with
  | nil => simp
  | cons u L ih =>
    have z : pureHelper i j u → own j u := by
      intro a
      obtain ⟨r,d⟩ := Bool.and_eq_true_iff.mp a
      have v : ¬terminal u := fun m => Triple.disjoint i si m r
      have l := (Bool.and_eq_true_iff.mp r).1
      exact Bool.and_eq_true_iff.mpr ⟨by simp [Triple.helper,l,v],d⟩
    rw [List.filter_cons,List.filter_cons]
    grind only [List.length_cons]

/-- Every family spanning the mixed helpers on side i has the indicated
    rank, determined by the number of available pure helpers. -/
theorem lowRankPure (q : Valid G) (s : Triple.Pair i j)
    (V : List Nib) (cover : ∀ g ∈ M G i j, nib i (val g) ∈ nibSums V) :
    min (5 - (P G i j).length) 4 ≤ V.length := by
  have k (v : MC.Side.Val) (m : v ∈ D G i j) : v.extractLsb' 0 4 ∈ nibSums V := by
    rcases seedLow _ m with ⟨a,l,e⟩|⟨a,l,b,k,_,e⟩
    · rw [←e];exact cover _ l
    rw [←e];exact nibAdd (cover _ l) (cover _ k)
  apply Nat.le_of_not_gt
  intro bad
  have cut := cutFive V (by omega) _ _ _ k
  by_cases z : (P G i j).length = 0
  · have le := subLen (show MC.Side.targets.Nodup by decide) (needsAll q s z)
    have size : MC.Side.targets.length = 8 := by decide
    omega
  by_cases a : (P G i j).length = 1
  · have := oneNeedsSix q s a
    omega
  by_cases b : (P G i j).length = 2
  · obtain ⟨x,y,l⟩ : ∃ x y : Nib, V ⊆ [x,y] := by
      have : V.length ≤ 2 := by omega
      match V with
      | [] => exact ⟨0,0,by simp⟩
      | [x] => exact ⟨x,0,by simp⟩
      | [x,y] => exact ⟨x,y,List.Subset.refl _⟩
      | _::_::_::_ => simp at this
    have e : nibSums [x,y] ⊆ [0,x,y,x ^^^ y] := by
      have t : ∀ x y : Nib, nibSums [x,y] ⊆ [0,x,y,x ^^^ y] := by native_decide
      exact t _ _
    have v : nibSums V ⊆ nibSums [x,y] := nibClosure (fun _ m => nibIncl (l m))
    exact MC.Side.twoSpace b (seedCover G i j) (fun t u => e (v (k t u))) (seededFree q s)
  have small : V.length ≤ 1 := by omega
  obtain ⟨x,t⟩ : ∃ x : Nib, V ⊆ [x] := by
    match V with
    | [] => exact ⟨0,by simp⟩
    | [x] => exact ⟨x,List.Subset.refl _⟩
    | _::_::_ => simp at small
  have v : nibSums V ⊆ nibSums [x] := nibClosure (fun _ m => nibIncl (t m))
  have line (y : Mask) (m : y ∈ wires G) (u : nib i y ≠ 0) (d : nib j y ≠ 0) :
      nib i y = x := by
    obtain ⟨g,mg,hp,r,l⟩ := helperSource q s m u d
    have gM : g ∈ M G i j := List.mem_filter.mpr ⟨mg,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨hp,bne_iff_ne.mpr (by rw [r];exact u)⟩,
        bne_iff_ne.mpr (by rw [l];exact d)⟩⟩
    have z : ∀ x y : Nib, y ∈ nibSums [x] → y ≠ 0 → y = x := by native_decide
    exact z x _ (v (r ▸ cover g gM)) u
  have u := pureFive q s (fun y m z d e f l r => (line y m e f).trans (line z d l r).symm)
  have w : (P G i j).length = (G.filter (pureHelper i j)).length := by simp only [P,List.length_map]
  omega

theorem lowRank (q : Valid G) (s : Triple.Pair i j)
    (_n : (G.filter Triple.helper).length ≤ 10) (_m : 1 ≤ (M G i j).length)
    (V : List Nib) (cover : ∀ g ∈ M G i j, nib i (val g) ∈ nibSums V) :
    min (5 - (G.filter (own j)).length) 4 ≤ V.length := by
  have z := lowRankPure q s V cover
  have w : (P G i j).length = (G.filter (pureHelper i j)).length := by simp only [P,List.length_map]
  have u := pureLeOwn s G
  omega

#print axioms lowRank
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
