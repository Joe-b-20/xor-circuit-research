import PrepaidSix
import SevenPure
import Clean2Pressure
import Feed34

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Exterior
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

theorem paidSeven33 (p : Valid F) (n : 1 ≤ Joint.paid F 7) :
    33 ≤ (F.filter charged).length := by
  by_cases c : (F.filter charged).length ≤ 33
  · have := live28 p c
    have := Seventh.fiveHigh p n
    have := split_charge F
    omega
  omega

/-- The cheap plans cannot economize at both projections at once.
    The stage either supplies two inactive keys or already pays for
    three gates on each of the two stripes feeding output group 2. -/
theorem forty (p : Valid F) (s : Plan88 F) (m : 2 ∈ affected F) (z : 2 ∉ branchBlocks F) :
    40 ≤ (F.filter charged).length + (F.filter pure2).length := by
  have six := sixPure p s m z
  obtain ⟨P,rfl,t,e⟩ := s
  by_cases f : Zones.feeds (Bundle.W P 7)
  · have := feed34 p t (Nat.le_of_eq e) f
    omega
  obtain ⟨_,_,_,_,_,h,_,_,_,q⟩ := Bundle.Stage.paidFacts t (Nat.le_of_eq e)
  obtain ⟨a,b⟩ := q f
  have := paidSeven33 p h
  have := sevenPure p m z a b
  omega

/-- Account for a clean sixth route and any work it shares with
    the other outputs via the initial stage. -/
theorem cleanSixCost (p : Valid F) (s : Plan88 F) (c : Clean F [6]) :
    38 + (F.filter charged).length + (F.filter pure2).length ≤ F.length := by
  have a := pairBill p s false c
  have b := visiblePartition F
  have u := (Exterior.table p.ok).2
  have d := three false p
  have l : 3 ≤ (F.filter (extra false)).length +
      shortCost (Exterior.captured F shortRows).length := by
    unfold shortCost
    repeat' first | omega | split
  omega

/-- The sixth route can instead have an exit. A crossing there has
    a physical cost even when values used by other outputs are recycled. -/
theorem singleSixCost (p : Valid F) (s : Plan88 F) (m : 6 ∈ affected F)
    (z : 6 ∉ branchBlocks F) :
    37 + (F.filter charged).length + (F.filter pure2).length +
      (if (Exterior.boundary F).contains 4 then 1 else 0) +
      (if Blend F false then 1 else 0) ≤ F.length := by
  have v := ShortPrice.rankFee p
  have k := mixPrice p s (Pay F 5) ShortPrice.noPay
  have w := ShortPrice.finalSix p m z
  have a := totalBillCount p
  omega

theorem paidPair (p : Valid F) (h : Bool) (c : Clean F [2,clean h]) :
    45 + (F.filter charged).length + (if (Exterior.boundary F).contains 4 then 1 else 0)
      ≤ F.length := by
  have := cost h p c
  have := seven h p
  have := (Exterior.table p.ok).2
  have := visiblePartition F
  omega

/-- If a cost-88 bundle exists and there is no branch on either
    2 or 6, then both routes must cross at size 77 or less.
    At 77 the two projection costs sum to exactly forty. -/
theorem unbranchedPlan (p : Valid F) (l : F.length ≤ 77) (s : Plan88 F)
    (z2 : 2 ∉ branchBlocks F) (z6 : 6 ∉ branchBlocks F) :
    F.length = 77 ∧ 2 ∈ affected F ∧ 6 ∈ affected F ∧
    (F.filter charged).length + (F.filter pure2).length = 40 ∧
    4 ∉ Exterior.boundary F ∧ ¬Blend F false := by
  have fee : 33 ≤ (F.filter charged).length := by
    obtain ⟨P,rfl,t,e⟩ := s
    exact paidSeven33 p (Bundle.Stage.paidFacts t (Nat.le_of_eq e)).2.2.2.2.2.1
  have m : 2 ∈ affected F := by
    apply Classical.byContradiction;intro n
    have c : Clean F [2] := cleanOf F (by decide) (List.Subset.refl _) (by simpa using n)
    by_cases h : 6 ∈ affected F
    · have v := ShortPrice.rankFee p
      have a := clean2BillCount p c
      have w := ShortPrice.finalSix p h z6
      have x := mixPrice p s (Pay F 5) ShortPrice.noPay
      omega
    have d : Clean F [2,6] := cleanOf F (by decide) (List.Subset.refl _) (by simp; exact ⟨n,h⟩)
    have := paidPair p false d
    omega
  have q := forty p s m z2
  have a : 6 ∈ affected F := by
    apply Classical.byContradiction;intro n
    have c : Clean F [6] := cleanOf F (by decide) (List.Subset.refl _) (by simpa using n)
    have := cleanSixCost p s c
    omega
  have y := singleSixCost p s a z6
  refine ⟨by omega,m,a,by omega,?_,?_⟩
  · intro b; rw [if_pos (List.contains_iff_mem.mpr b)] at y;omega
  intro b;rw [if_pos b] at y;omega

theorem planBranch (ok : Computes F) (l : F.length ≤ 76) (s : Plan88 F) :
    2 ∈ branchBlocks F ∨ 6 ∈ branchBlocks F := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨z2,z6⟩ := not_or.mp no
  have := (unbranchedPlan p (by omega) s z2 z6).1
  omega

/-- This holds at any routed cost, including when the allocation
    does not attain its lower bound. -/
theorem unbranched89 (ok : Computes F) (l : F.length ≤ 76)
    (z2 : 2 ∉ branchBlocks F) (z6 : 6 ∉ branchBlocks F) :
    (∀ P : Bundle.Plan, P.root = F → Bundle.Valid P → 89 ≤ Bundle.totalCost P) ∧
    89 + 2*(affected F).length + (branchBlocks F).length ≤ routedCost F := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have no : ¬Plan88 F := fun k => (planBranch ok l k).elim z2 z6
  constructor
  · intro P h v
    have := Bundle.cost88 v
    have n : Bundle.totalCost P ≠ 88 := fun e => no ⟨P,h,v,e⟩
    omega
  have := Trail.pressure p
  have u : routedCost F ≠ 88 + 2*(affected F).length + (branchBlocks F).length :=
    fun e => no (planOfSat (equalityCase p e))
  omega

end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
