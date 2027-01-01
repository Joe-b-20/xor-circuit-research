import OddOrigins
import OddRoot
import HeatEight
import MissingEffective
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open TwoHoles Core.Trim
variable {K : Mask}

/-- With no odd read, seven of the eight hot entries must end on
even wires. A single odd stripe-2 value cannot serve four rows. -/
theorem mustReadOdd (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (u8 : direct F) (cap8 : (F.filter heated).length ≤ 8)
    (n : effective F = 1) (a : Concentrated F K) :
    1 ≤ ((keyReads F K).filter odd2).length := by
  apply Nat.le_of_not_gt
  intro lo
  have zero : ∀ x ∈ keyReads F K, odd2 x = false := by
    intro x m
    cases o : odd2 x
    · rfl
    have := List.length_pos_of_mem (List.mem_filter.mpr ⟨m,o⟩)
    omega
  have := evenHotSeven p.ok a.through zero
  have := splitHot F
  have cap : (F.filter oddHot).length ≤ 1 := by omega
  have cover : ∃ u : Nib, ∀ g ∈ F.filter oddHot, nib 2 (val g) = u := by
    cases e : (F.filter oddHot) with
    | nil => exact ⟨0,by simp⟩
    | cons g G =>
      rw [e,List.length_cons] at cap
      rw [List.length_eq_zero_iff.mp (show G.length = 0 by omega)]
      exact ⟨nib 2 (val g),by simp⟩
  obtain ⟨u,w⟩ := cover
  suffices 3 ≤ effective F by omega
  apply oneOddEffective (u:=u) p out u8 a.live a.atKey
  intro x m k j
  have v : ¬quiet x := fun h => a.live (k.symm.trans ((keyZero _).mp h))
  obtain ⟨_,g,mg,eq⟩ := oddOrigins p a.through zero m v j
  exact eq.trans (w g mg)

/-- Some linear test sees at least two more uses at the repeated key
than it sees among all visible target rows. -/
theorem savingsDirect (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (u8 : direct F) (cap8 : (F.filter heated).length ≤ 8)
    (n : effective F = 1) (a : Concentrated F K) :
    ∃ c, Character c ∧ ((outputs.filter fun x => !quiet x).filter c).length + 2 ≤
      ((keyReads F K).filter c).length := by
  apply Classical.byContradiction
  intro bad
  have lim (c) (b : Character c) : ((keyReads F K).filter c).length ≤
      ((outputs.filter fun x => !quiet x).filter c).length + 1 := by
    apply Nat.le_of_not_gt;intro w;exact bad ⟨c,b,by omega⟩
  have le := lim _ oddChar
  rw [odd2Visible] at le
  have lo := mustReadOdd p out u8 cap8 n a
  obtain ⟨t,m,r⟩ := missingEffective p out u8 n a.through a.live
  apply r
  apply oddTriples p.ok a.through (by omega) _ _ t m
  · intro i u
    have := lim _ (chiCharacter u)
    rw [chiVisible u] at this;exact this
  intro i u
  have := lim _ (chiOddChar u)
  rw [chiOddVisible u] at this;exact this

theorem twoSavings (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (n : over F = 1) (a : Concentrated F K) :
    ∃ c, Character c ∧ ((outputs.filter fun x => !quiet x).filter c).length + 2 ≤
      ((keyReads F K).filter c).length := by
  have := (crossing p.ok (by omega)).2
  have := (compareRepeats F).1
  exact savingsDirect p out (uniqueInput p out num z) (heatEight p out num z) (by omega) a

theorem focused35 (p : Valid F)
    (low : over F + (F.filter incoming).length + (F.filter aux2).length ≤ 16) :
    35 ≤ (F.filter charged).length ∧ (evenActive F → 36 ≤ (F.filter charged).length) := by
  obtain ⟨num,n,o,z,out,_⟩ := exactJoint p.ok low
  obtain ⟨K,a⟩ := concentrate p out num z n
  obtain ⟨x,mx,y,my,e,q,ne⟩ := a.pair
  obtain ⟨c,b,r⟩ := twoSavings p out num z o a
  have := chargeRead p b a.through a.live mx my e q ne
  refine ⟨by omega,?_⟩
  intro par
  by_cases k : TwoGap.Shear.odd K
  · have := oddCharge p a par k;omega
  obtain ⟨x,mx,y,my,e,q,d⟩ := a.displaced
  have := evenRead p b a.through a.live mx my e q d n par (by simpa using k)
  omega
#print axioms focused35
end MC.Cut.Strip.Fold.Triad.Exterior
