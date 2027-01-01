import CrossingCertificate
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh
variable {e : Mask}

/-- The helpers declared pure form a sublist of those with the other
coordinate zero. Extra zero coordinates only weaken this bound. -/
private theorem pureLeOwn (G : List Gate) (s : Triple.Pair i j) :
    (P G i j).length ≤ (G.filter (own j)).length := by
  have si : i = 0 ∨ i = 3 := s.imp And.left And.left
  rw [P,List.length_map]
  induction G with
  | nil => simp
  | cons u G ih =>
    have inc : pureHelper i j u → own j u := by
      intro a
      obtain ⟨r,d⟩ := Bool.and_eq_true_iff.mp a
      have v : ¬terminal u := fun m => Triple.disjoint i si m r
      have l := (Bool.and_eq_true_iff.mp r).1
      exact Bool.and_eq_true_iff.mpr ⟨by simp [Triple.helper,l,v],d⟩
    rw [List.filter_cons,List.filter_cons]
    grind only [List.length_cons]

private theorem seedCount (q : Valid G) (s : Triple.Pair i j) :
    (if (G.filter (own j)).length = 0 then 8 else
     if (G.filter (own j)).length = 1 then 6 else 0) ≤ (D G i j).length := by
  have p := pureLeOwn G s
  by_cases z : (P G i j).length = 0
  · have n : 8 ≤ (D G i j).length := subLen (xs:=MC.Side.targets) (by decide)
      (fun _ m => needsAll q s z m)
    split <;> first | omega | split <;> omega
  by_cases h : (P G i j).length = 1
  · have := oneNeedsSix q s h
    split <;> first | omega | split <;> omega
  split <;> first | omega | split <;> omega

/-- Distinct-coordinate bound valid after identifying duplicate pairs.
Only coverage of the two visible coordinates is needed. -/
theorem lowScore {α : Type} (q : Valid G) (s : Triple.Pair i j) (U : List α) (f g : α → Nib)
    (cover : ∀ h ∈ M G i j, ∃ v ∈ U, f v = nib i (val h) ∧ g v = nib j (val h)) :
    2 * (if (G.filter (own j)).length = 0 then 8 else
         if (G.filter (own j)).length = 1 then 6 else 0) ≤
      2 * (MC.Bipolar.distinctKeys f U).length +
        (U.length - (MC.Bipolar.distinctKeys g U).length + 1) *
        (U.length - (MC.Bipolar.distinctKeys g U).length) := by
  let proj (v : MC.Side.Val) := v.extractLsb' 0 4
  have d : ((D G i j).map proj).Sublist (MC.Side.targets.map proj) :=
    List.filter_sublist.map proj
  have nd : ((D G i j).map proj).Nodup := d.nodup (by unfold proj;decide)
  have ne : (0 : Nib) ∉ (D G i j).map proj := fun v =>
    (show (0 : Nib) ∉ MC.Side.targets.map proj by unfold proj;decide) (d.subset v)
  have scored : ∀ t ∈ (D G i j).map proj, MC.Bipolar.scored f g U t := by
    intro t m
    obtain ⟨v,u,rfl⟩ := List.mem_map.mp m
    rcases seedLow v u with ⟨a,m,e⟩|⟨a,m,b,n,k,e⟩
    · obtain ⟨x,h,r,_⟩ := cover _ m
      exact .inl ⟨x,h,r.trans e⟩
    obtain ⟨x,h,r,t⟩ := cover _ m
    obtain ⟨y,w,l,z⟩ := cover _ n
    exact .inr ⟨x,h,y,w,t.trans (k.trans z.symm),by rw [r,l];exact e⟩
  have bound := MC.Bipolar.scoredBound f g nd ne scored
  rw [List.length_map] at bound
  exact Nat.le_trans (Nat.mul_le_mul_left _ (seedCount q s)) bound

/-- A score of eight cannot be covered by the duplicate classes after
allowing for either pure side. The cap leaves at most seven classes. -/
theorem shearImpossible (a b m k r s : Nat) (ha : a ≤ 3) (hb : b ≤ 3)
    (n : a+b+m ≤ 11) (uk : k ≤ m) (ur : r ≤ k) (us : s ≤ k)
    (lr : min (5-a) 4 ≤ r) (ls : min (5-b) 4 ≤ s)
    (dr : 2 * (if a=0 then 8 else if a=1 then 6 else 0) ≤ 2*r + (k-s+1)*(k-s))
    (ds : 2 * (if b=0 then 8 else if b=1 then 6 else 0) ≤ 2*s + (k-r+1)*(k-r))
    (cap : 4*8 ≤ 4*(if a=1 then 1 else 0) + 4*(if b=1 then 1 else 0) + (m-k+1)^2) : False := by
  have room : a+b+k ≤ 7 := by
    by_cases h : 4 ≤ m-k
    · omega
    have l : (m-k+1)^2 ≤ 4*4 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    split at cap <;> split at cap <;> omega
  have strict : a+b+k ≤ 6 ∨ (a=1 ∧ b=1) := by
    by_cases h : 5 ≤ m-k
    · exact .inl (by omega)
    have l : (m-k+1)^2 ≤ 5*5 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    split at cap <;> split at cap <;> omega
  have check : ∀ a ∈ List.range 4, ∀ b ∈ List.range 4, ∀ k ∈ List.range 8,
      a+b+k ≤ 7 → (a+b+k ≤ 6 ∨ (a=1 ∧ b=1)) →
      ∀ r ∈ List.range (k+1), ∀ s ∈ List.range (k+1),
      min (5-a) 4 ≤ r → min (5-b) 4 ≤ s →
      2 * (if a=0 then 8 else if a=1 then 6 else 0) ≤ 2*r + (k-s+1)*(k-s) →
      2 * (if b=0 then 8 else if b=1 then 6 else 0) ≤ 2*s + (k-r+1)*(k-r) → False := by
    decide +kernel
  exact check a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr (by omega))
    k (List.mem_range.mpr (by omega)) room strict
    r (List.mem_range.mpr (by omega)) s (List.mem_range.mpr (by omega)) lr ls dr ds
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
