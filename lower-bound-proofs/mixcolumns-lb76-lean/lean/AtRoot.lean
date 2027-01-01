import Complete95

namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Bridge Physical Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {F G : List Gate}

/-- Rebuild the successive conditions without changing the chosen circuit.
The schedule and liveness conditions in Echo hold for every minimum. -/
private theorem sameCircuit (m : Minimum F) (l : F.length ≤ 87) : SpanX.Obstruction F := by
  have p : Routes.Valid F := ⟨m.1,freshLeast (asRun m.1) (leastBoth m)⟩
  have c := Portals.refineCandidate (Echo.forMinimum m l)
  have rem : Portals.Remaining F :=
    ⟨c,fun k z => (Portals.frontier92 p k z).2,fun w _ => Portals.saturated p w⟩
  obtain ⟨ρ,e⟩ := Harbor.editExists p
  have r : Ripple.Survivor F :=
    ⟨rem,Ripple.global p,Ripple.deficit p l,⟨ρ,e,fun _ => e.price p⟩,
      fun k _ => Ripple.singleBlock p k,Ripple.edgeCases p⟩
  exact SpanX.strengthen (Bridge.strengthen (Relay.strengthen
    (Fold.strengthen (Replay.strengthen r l))))

private theorem atCandidate (m : Minimum F) (l : F.length ≤ 87) : Triad.Candidate F := by
  have b := sameCircuit m l
  have p := b.valid
  refine ⟨b,MC.unrestricted76 m.1,l,fun _ => unrestrictedReuse p,?_,tight76 p⟩
  intro k
  have high := charge94 historical p k
  have := Routes.balance F
  exact ⟨RankEdit.Pair.rank77 p k,high,by omega,RankEdit.outside77 p k,
    Drop.classify94 history94 p k⟩

/-- Every minimum of size at most 87 satisfies the full obstruction,
including a minimum chosen by a secondary optimization criterion. -/
theorem atMinimum95 (m : Minimum F) (l : F.length ≤ 87) : Obstruction95 F := by
  have b := atCandidate m l
  have p := b.previous.valid
  refine ⟨b,fun _ => Multi.adjacent p,Multi.incidenceBound p,mustCross p,
    spread77 p,excluded p,allocatedGap p,at94 p,?_⟩
  intro s
  exact ⟨(charge95 p s).1,(charge95 p s).2,at95 p s⟩

/-- At the current lower bound a valid circuit is automatically minimum. -/
theorem atRoot76 (p : Routes.Valid F) (l : F.length ≤ 76) : Obstruction95 F :=
  atMinimum95 ⟨p.ok,fun _ ok => Nat.le_trans l (MC.unrestricted76 ok)⟩ (by omega)

/-- The witness is simultaneously minimum and subject to all the tests. -/
theorem minimum95 (h : Computes G) (l : G.length ≤ 87) :
    ∃ F, Minimum F ∧ F.length ≤ G.length ∧ Obstruction95 F := by
  obtain ⟨F,m,n⟩ := Echo.chooseShortest h
  exact ⟨F,m,n,atMinimum95 m (Nat.le_trans n l)⟩

end MC.Cut.Strip.Fold.Triad.Core
