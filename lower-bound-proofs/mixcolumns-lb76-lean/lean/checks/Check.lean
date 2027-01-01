import Endpoint76
import Lean

open Lean

/-- Traverse all dependencies once. A missing root, a non-theorem root,
    a missing dependency, or a new axiom fails the run. -/
def auditProofs (roots : List Name) : CoreM Unit := do
  let env ← getEnv
  let mut s : CollectAxioms.State := {}
  for c in roots do
    let some (.thmInfo _) := env.checked.get.find? c | throwError "Missing theorem {c}"
    IO.println s!"Checking {c}"
    s := (((CollectAxioms.collect c).run env).run s).2
  let mut count := 0
  for n in s.visited do
    let some _ := env.checked.get.find? n | throwError "Missing declaration {n}"
    count := count + 1
  let allowed := [`propext, `Quot.sound, `Classical.choice, `Lean.ofReduceBool, `Lean.trustCompiler]
  for n in s.axioms do
    unless allowed.contains n do throwError "Unexpected axiom {n}"
  IO.println s!"Verified {roots.length} roots, {count} declarations"
  IO.println s!"Axiom union {s.axioms}"

example : MC.Side.Optimal.table.length = 376 := by native_decide
example : MC.ThinFace.triples.length = 35 := by native_decide

open MC MC.Cut MC.Cut.Strip MC.Cut.Strip.Fold MC.Cut.Strip.Fold.Triad
open MC.Cut.Strip.Fold.Triad.Physical
open MC.Cut.Strip.Fold.Triad.Exterior
open MC.Cut.Strip.Fold.Triad.TwoHoles (aux2)
variable {F : List Gate}

example (ok : Computes F) (l : F.length ≤ 76) :
    97 ≤ Routes.routedCost F ∧ 21 + Routes.absent F ≤ Routes.repeats F :=
  (Core.routed97 ok l).2

example (ok : Computes F) (r : Routes.routedCost F ≤ 96) : 77 ≤ F.length :=
  Core.through96 ok r

example (ok : Computes F) (h : Clean F [5,6,7]) : 77 ≤ F.length :=
  Core.clean77Submitted ok (.inl h)

example (ok : Computes F) (l : F.length ≤ 76) (s : QuietRoutes.Plan88 F) :
    2 ∈ Trail.branchBlocks F ∨ 6 ∈ Trail.branchBlocks F :=
  QuietRoutes.planBranch ok l s

example (ok : Computes F) (m : ∃ x ∈ wires F, nib 0 x ≠ 0 ∧ nib 3 x ≠ 0) :
    11 ≤ (F.filter Triple.helper).length ∧ 27 ≤ (F.filter Triple.live).length :=
  Core.submittedMixed ok m

example (ok : Computes F) (low : Exterior.visible F + (F.filter aux2).length ≤ 49) :
    HighReleases F :=
  (floor49Any ok low).2

example : MC.Optimal88 ↔ ¬∃ F, Core.SeparationCandidate F := Core.separationGoal

#print axioms MC.Cut.Strip.Fold.Triad.Core.routed97

example : (∃ F, computes12 F ∧ F.length = 34) ∧ (∀ F, computes12 F → 34 ≤ F.length) := Exterior.optimal34
example {F : List Gate} (ok : Computes F) : 46 ≤ (allKeys F).length ∧ 48 ≤ visible F :=
  Exterior.exactCounts.1 F ok
example : ∃ F, Computes F ∧ F.length = 88 := MC.upper88

example {F : List Gate} (ok : Computes F) (h : F.length ≤ 76) :
    ¬safe F [] ∨ 6 + over F ≤ debt F [] := necessaryExits ok h
example {F : List Gate} (ok : Computes F) (h : F.all (fun g => !cancels g)) :
    82 + over F ≤ F.length := (noExit82 ok h).2
example {F : List Gate} (ok : Computes F) : 36 ≤ (F.filter (Peel.active (Peel.triple 3))).length :=
  Peel.triple36 ok


example (ok : Computes F) (h : F.length ≤ 76) :
    Core.twoOf (Lens.affected F) 0 3 7 ∧ Core.twoOf (Lens.affected F) 2 5 6 :=
  Core.triangles76 ok h

example (ok : Computes F) (h : (Lens.affected F).length ≤ 3) :
    77 ≤ F.length := Core.throughThree ok h

example (ok : Computes F) (h : F.length ≤ 76) :
    98 ≤ Routes.routedCost F ∧ 22 + Routes.absent F ≤ Routes.repeats F :=
  (Core.routed98 ok h).2

example (ok : Computes F) (h : Routes.repeats F ≤ 21 + Routes.absent F) :
    77 ≤ F.length := Core.net21 ok h

example (ok : Computes F) (h : F.length ≤ 76) (s : QuietRoutes.Plan88 F) :
    QuietRoutes.profile F ∈ QuietRoutes.mixedProfiles := QuietRoutes.planFour ok h s

example (ok : Computes F) (h : F.length ≤ 76) (P : Bundle.Plan) (r : P.root = F)
    (v : Bundle.Valid P) : 89 ≤ Bundle.totalCost P := QuietRoutes.plans89 ok h P r v

example (ok : Computes F) (h : F.length ≤ 76) :
    Core.Endpoint76 F := Core.endpoint76 ok h

example : (∀ F, Computes F → 77 ≤ F.length) ↔ ¬ ∃ F, Core.Endpoint76 F :=
  Core.nextPhysical

#print axioms MC.Cut.Strip.Fold.Triad.Core.endpoint76

#eval auditProofs [
  `MC.upper88,
  `MC.depth_five,
  `MC.correct88,
  `MC.Side.Optimal.optimal,
  `MC.Side.Optimal.exchange,
  `MC.Side.Optimal.fresh_unique,
  `MC.ThinFace.checked,
  `MC.unrestricted76,
  `MC.interval76,
  `MC.Cut.Strip.Fold.Triad.TwoGap.tenSeparated,
  `MC.Cut.Strip.Fold.Triad.Exterior.even34,
  `MC.Cut.Strip.Fold.Triad.Exterior.guarded,
  `MC.Cut.Strip.Fold.Triad.Exterior.smallSubtotal,
  `MC.Cut.Strip.Fold.Triad.Exterior.clean567_77,
  `MC.Cut.Strip.Fold.Triad.Exterior.cleanAt77,
  `MC.Cut.Strip.Fold.Triad.Exterior.cleanSeven34,
  `MC.Cut.Strip.Fold.Triad.Exterior.overSparse,
  `MC.Cut.Strip.Fold.Triad.Exterior.feedAny,
  `MC.Cut.Strip.Fold.Triad.Exterior.anyEven33,
  `MC.Cut.Strip.Fold.Triad.Exterior.highReleases,
  `MC.Cut.Strip.Fold.Triad.Exterior.highBranch,
  `MC.Cut.Strip.Fold.Triad.Exterior.floor49Any,
  `MC.Cut.Strip.Fold.Triad.Exterior.branch49,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.sevenPure,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.sixPure,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.forty,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.singleSixCost,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.cleanSixCost,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.paidPair,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.unbranchedPlan,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.planBranch,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.unbranched89,
  `MC.Cut.Strip.Fold.Triad.Core.planCharge,
  `MC.Cut.Strip.Fold.Triad.Core.cheapestKeys,
  `MC.Cut.Strip.Fold.Triad.Core.submittedMixed,
  `MC.Cut.Strip.Fold.Triad.Core.clean77Submitted,
  `MC.Cut.Strip.Fold.Triad.Core.no023,
  `MC.Cut.Strip.Fold.Triad.Core.at76,
  `MC.Cut.Strip.Fold.Triad.Core.routed97,
  `MC.Cut.Strip.Fold.Triad.Core.through96,
  `MC.Cut.Strip.Fold.Triad.Core.net20,
  `MC.Cut.Strip.Fold.Triad.Core.submittedCandidate,
  `MC.Cut.Strip.Fold.Triad.Core.separationGoal,
  `MC.Cut.Strip.Fold.Triad.LocalSeven.optimum,
  `MC.Cut.Strip.Fold.Triad.LocalSeven.control,
  `MC.Cut.Strip.Fold.Triad.LocalSeven.noFourGateSaving,
  `MC.Cut.Strip.Fold.Triad.TwoGap.spaceClosed,
  `MC.Cut.Strip.Fold.Triad.TwoGap.Slice.twoFull,
  `MC.Cut.Strip.Fold.Triad.TwoGap.threeMixedRank,
  `MC.Cut.Strip.Fold.Triad.TwoGap.sevenLarge,
  `MC.Cut.Strip.Fold.Triad.TwoGap.Shear.neededScore,
  `MC.Cut.Strip.Fold.Triad.TwoGap.Shear.neededStrong,
  `MC.Cut.Strip.Fold.Triad.TwoGap.Shear.noSmallSide,
  `MC.Cut.Strip.Fold.Triad.TwoGap.oneMixedOnly,
  `MC.Cut.Strip.Fold.Triad.TwoGap.Shear.fixedLowNoMix,
  `MC.Cut.Strip.Fold.Triad.TwoGap.Shear.isolatedFourteenEven,
  `MC.Cut.Strip.Fold.Triad.TwoGap.Shear.mixedAt33,
  `MC.Cut.Strip.Fold.Triad.TwoGap.Shear.distinctMixed,
  `MC.Cut.Strip.Fold.Triad.Exterior.eightMixed,
  `MC.Cut.Strip.Fold.Triad.Exterior.overCost33,
  `MC.Cut.Strip.Fold.Triad.Exterior.overVisible33,
  `MC.Cut.Strip.Fold.Triad.Exterior.overPrice47,
  `MC.Cut.Strip.Fold.Triad.Exterior.joint50,
  `MC.Cut.Strip.Fold.Triad.Exterior.anyEven34,
  `MC.Cut.Strip.Fold.Triad.Exterior.branchAt33,
  `MC.Cut.Strip.Fold.Triad.Exterior.ExactCharge.thirteen,
  `MC.Cut.Strip.Fold.Triad.Exterior.floorFifty,
  `MC.Cut.Strip.Fold.Triad.Exterior.oddConflicts33,
  `MC.Cut.Strip.Fold.Triad.Exterior.mixedLowEight,
  `MC.Cut.Strip.Fold.Triad.Exterior.twoLabelsAt33,
  `MC.Cut.Strip.Fold.Triad.Exterior.eightUnique,
  `MC.Cut.Strip.Fold.Triad.Exterior.tightShear,
  `MC.Cut.Strip.Fold.Triad.Exterior.plan34,
  `MC.Cut.Strip.Fold.Triad.Exterior.twoBranches,
  `MC.Cut.Strip.Fold.Triad.Exterior.unrestrictedPrices,
  `MC.Cut.Strip.Fold.Triad.Exterior.liveAt33,
  `MC.Cut.Strip.Fold.Triad.Exterior.priceStep,
  `MC.Cut.Strip.Fold.Triad.Exterior.branchPrice33,
  `MC.Cut.Strip.Fold.Triad.Exterior.submittedKeys,
  `MC.Cut.Strip.Fold.Triad.Exterior.keyGoal,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.cleanPair78,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.noBranch78,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.forcedAt77,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.Quotient.actualSix,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.tightPlan,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.exactRepeats,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.countEleven,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.planEleven,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.stageShape,
  `MC.Cut.Strip.Fold.Triad.Exterior.dimensions,
  `MC.Cut.Strip.Fold.Triad.Exterior.upper34,
  `MC.Cut.Strip.Fold.Triad.Exterior.lower34,
  `MC.Cut.Strip.Fold.Triad.Exterior.optimal34,
  `MC.Cut.Strip.Fold.Triad.Exterior.extendTwelve,
  `MC.Cut.Strip.Fold.Triad.Exterior.overCost34,
  `MC.Cut.Strip.Fold.Triad.Exterior.visible48,
  `MC.Cut.Strip.Fold.Triad.Exterior.optimalProjection,
  `MC.Cut.Strip.Fold.Triad.Exterior.lift34Counts,
  `MC.Cut.Strip.Fold.Triad.Exterior.census,
  `MC.Cut.Strip.Fold.Triad.Exterior.lower46,
  `MC.Cut.Strip.Fold.Triad.Exterior.exactCounts,
  `MC.Cut.Strip.Fold.Triad.TwoGap.Shear.noCompact33,
  `MC.Cut.Strip.Fold.Triad.TwoGap.Shear.fourPure,
  `MC.Cut.Strip.Fold.Triad.TwoGap.Shear.rigidAxis,
  `MC.Cut.Strip.Fold.Triad.TwoGap.Shear.conflictBudget,
  `MC.Cut.Strip.Fold.Triad.TwoGap.Chrono.bound,
  `MC.Cut.Strip.Fold.Triad.TwoGap.Shear.axisNeeds,
  `MC.Cut.Strip.Fold.Triad.TwoGap.Label.oneFull,
  `MC.Bipolar.rowScores,
  `MC.Side.PureCount.triangleBudget,
  `MC.Side.PureCount.incompatible,
  `MC.QuietTranspose.transpose,
  `MC.QuietMap.lower26,
  `MC.QuietMap.lower34,
  `MC.QuietMap.upper34,
  `MC.QuietMap.exact34,
  `MC.QuietGauge.price,
  `MC.QuietGauge.gauge,
  `MC.QuietGauge.transfer,
  `MC.QuietGauge.outsideBlocked,
  `MC.QuietGauge.allCenters,
  `MC.QuietGauge.physical,
  `MC.QuietGauge.endpoint,
  `MC.Centres.attach,
  `MC.Cut.Strip.Fold.Triad.Exterior.noRootRepeat,
  `MC.Cut.Strip.Fold.Triad.Exterior.debtLe,
  `MC.Cut.Strip.Fold.Triad.Exterior.replayQuiet,
  `MC.Cut.Strip.Fold.Triad.Exterior.replayPrice,
  `MC.Cut.Strip.Fold.Triad.Exterior.price82,
  `MC.Cut.Strip.Fold.Triad.Exterior.strongPrice82,
  `MC.Cut.Strip.Fold.Triad.Exterior.necessarySharing,
  `MC.Cut.Strip.Fold.Triad.Exterior.necessaryExits,
  `MC.Cut.Strip.Fold.Triad.Exterior.noExit82,
  `MC.Cut.Strip.Fold.Triad.Exterior.witnessAccounting,
  `MC.Cut.Strip.Fold.Triad.Exterior.liftAccounting,
  `MC.Cut.Strip.Fold.Triad.Exterior.accounting,
  `MC.Cut.Strip.Fold.Triad.Exterior.through81,
  `MC.Belt.optimum18,
  `MC.Peel.first18,
  `MC.Peel.doubleRank,
  `MC.Peel.countTwo,
  `MC.Cut.Strip.Fold.Triad.Hybrid.reconstruct,
  `MC.Cut.Strip.Fold.Triad.Hybrid.lower,
  `MC.Cut.Strip.Fold.Triad.Hybrid.physical,
  `MC.Cut.Strip.Fold.Triad.Hybrid.endpoint,
  `MC.Cut.Strip.Fold.Triad.Hybrid.canonicalValid,
  `MC.Cut.Strip.Fold.Triad.Hybrid.universal,
  `MC.Cut.Strip.Fold.Triad.Hybrid.pickValid,
  `MC.Cut.Strip.Fold.Triad.Hybrid.everyFallback,
  `MC.Cut.Strip.Fold.Triad.Hybrid.substitutions,
  `MC.Peel.startReserve,
  `MC.Peel.Reserve.reduce,
  `MC.Peel.Reserve.extend,
  `MC.Peel.fours,
  `MC.Peel.support2345,
  `MC.Peel.support015,
  `MC.Fringe.count,
  `MC.Fringe.span,
  `MC.Peel.triple36,
  `MC.Peel.allFive,
  `MC.Cut.Strip.Fold.Triad.Exterior.jointPrices34,
  `MC.Cut.Strip.Fold.Triad.Exterior.clean56AtLeast77,
  `MC.Cut.Strip.Fold.Triad.Exterior.overPrice48,
  `MC.Cut.Strip.Fold.Triad.Exterior.subtotal51,
  `MC.Cut.Strip.Fold.Triad.Exterior.floor51,
  `MC.Cut.Strip.Fold.Triad.Exterior.repeatFree52,
  `MC.Cut.Strip.Fold.Triad.Exterior.doubleAt51,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.cleanPair79,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.noBranch79,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.forcedAt78,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.clean56At77,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.clean56NoRepeat,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.Quotient.endpointFive,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.Quotient.throughFive,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.Quotient.actualFive,
  `MC.Cut.Strip.Fold.Triad.Physical.outsideThree,
  `MC.Cut.Strip.Fold.Triad.Physical.clean0127cost,
  `MC.Cut.Strip.Fold.Triad.Physical.last356,
  `MC.Cut.Strip.Fold.Triad.Physical.last235cost,
  `MC.Cut.Strip.Fold.Triad.Physical.clean347,
  `MC.Cut.Strip.Fold.Triad.Physical.last0256,
  `MC.Cut.Strip.Fold.Triad.Physical.clean017,
  `MC.Cut.Strip.Fold.Triad.Physical.last2356,
  `MC.Cut.Strip.Fold.Triad.Physical.wrapAt76,
  `MC.Cut.Strip.Fold.Triad.Core.twoOrBoth,
  `MC.Cut.Strip.Fold.Triad.Core.twoTrios,
  `MC.Cut.Strip.Fold.Triad.Core.threeAt77,
  `MC.Cut.Strip.Fold.Triad.Core.fourAt76,
  `MC.Cut.Strip.Fold.Triad.Core.throughThree,
  `MC.Cut.Strip.Fold.Triad.Core.at97,
  `MC.Cut.Strip.Fold.Triad.Core.triangleCount,
  `MC.Cut.Strip.Fold.Triad.Core.triangles76,
  `MC.Cut.Strip.Fold.Triad.Core.triangleFour,
  `MC.Cut.Strip.Fold.Triad.Core.triangle77,
  `MC.Cut.Strip.Fold.Triad.Core.fullEndpoint,
  `MC.GiftTen.nine,
  `MC.GiftTen.twelve,
  `MC.GiftTen.attain,
  `MC.GiftTen.exactPrices,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.forcedOutside2,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.noTriangle2,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.nineLocal,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.onlyLocalQuiet,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.highCost,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.highAlone,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.shortBudget,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.noLightTwo,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.saveFourTwo,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.noOneShort,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.lightNine,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.lightSig,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.lightProfiles,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.budgetProfiles,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.budgetSig,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.noLowBudget,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.mixedSeen,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.planFour,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.planTransfers,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.noLightPlan,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.planSavingFour,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.noSaturation,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.highCore,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.planTwo,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.noPlan88,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.plans89,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.plan77,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.UpperInputs.capturedCost,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover.paritySeven,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover.noZeroSig,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover.closedHigh,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover.separateHigh,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover.separateBound,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover.narrowParents,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover.onlyMixedClosed,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover.noOneFour,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover.noOneThree,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover.Three.impossible,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover.Three.no_pick,
  `MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover.Three.no_mixed,
  `MC.Cut.Strip.Fold.Triad.LocalWindows.extract,
  `MC.Cut.Strip.Fold.Triad.LocalWindows.twelve,
  `MC.Cut.Strip.Fold.Triad.LocalWindows.ten,
  `MC.Cut.Strip.Fold.Triad.LocalWindows.localTwelve,
  `MC.Cut.Strip.Fold.Triad.LocalWindows.localTen,
  `MC.Cut.Strip.Fold.Triad.LocalWindows.together,
  `MC.Cut.Strip.Fold.Triad.LocalWindows.price,
  `MC.Cut.Strip.Fold.Triad.LocalWindows.combined,
  `MC.Cut.Strip.Fold.Triad.LocalWindows.pair77,
  `MC.Cut.Strip.Fold.Triad.LocalWindows.forkOrThree,
  `MC.Cut.Strip.Fold.Triad.Core.fiveOfThree,
  `MC.Cut.Strip.Fold.Triad.Core.exactFour,
  `MC.Cut.Strip.Fold.Triad.Core.cleanShort,
  `MC.Cut.Strip.Fold.Triad.Core.oneAt97,
  `MC.Cut.Strip.Fold.Triad.Core.unbranched99,
  `MC.Cut.Strip.Fold.Triad.Core.strictPressure,
  `MC.Cut.Strip.Fold.Triad.Core.routed98,
  `MC.Cut.Strip.Fold.Triad.Core.through97,
  `MC.Cut.Strip.Fold.Triad.Core.net21,
  `MC.Cut.Strip.Fold.Triad.Core.at98,
  `MC.Cut.Strip.Fold.Triad.Core.endpoint98,
  `MC.Cut.Strip.Fold.Triad.Core.stageCard,
  `MC.Cut.Strip.Fold.Triad.Core.stageTransfer,
  `MC.Cut.Strip.Fold.Triad.Core.excludedStage,
  `MC.Cut.Strip.Fold.Triad.Core.lensIdentity,
  `MC.Cut.Strip.Fold.Triad.Core.witnessPlan,
  `MC.Cut.Strip.Fold.Triad.Core.differentStage,
  `MC.Cut.Strip.Fold.Triad.Core.projected89,
  `MC.Cut.Strip.Fold.Triad.Core.projectedNet12,
  `MC.Cut.Strip.Fold.Triad.Core.tight89,
  `MC.Cut.Strip.Fold.Triad.Core.patternSizes,
  `MC.Cut.Strip.Fold.Triad.Core.patterns,
  `MC.Cut.Strip.Fold.Triad.Core.edge98,
  `MC.Cut.Strip.Fold.Triad.Core.nonLight99,
  `MC.Cut.Strip.Fold.Triad.Core.endpoint76,
  `MC.Cut.Strip.Fold.Triad.Core.nextPhysical]
