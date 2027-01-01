import QuietDouble
import ArchEdge

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

private theorem residueOff {x w Y M : Mask} (d : w &&& M = 0) (e : x ^^^ (x &&& w) = Y) :
    x &&& M = 0 ↔ Y &&& M = 0 := by bv_decide

private theorem nonsame {x y : Mask} (n : y ≠ x) : x ^^^ y ≠ 0 := by bv_decide

private theorem clip {x y w : Mask} (h : (x ^^^ y) &&& w = x ^^^ y) :
    x ^^^ y = (x &&& w) ^^^ (y &&& w) := by bv_decide

/-- A single foreign residue reaches all the nonlocal, low-bearing
    operands in the stripe-2 computation. If one such operand vanishes
    on M, the four independent rows must then fit into the helper span. -/
private theorem lowOutsideImpossible (p : Valid F)
    {Y M : Mask} (u : ∀ a ∈ arrivals F 2, signal F a = Y)
    (disj : Lens.window 2 &&& M = 0)
    (off : ∀ g ∈ F, val g ∈ primary (col 2) → seeAt 2 g.1 ≠ g.1 ∧ seeAt 2 g.2 ≠ g.2)
    {H : List Mask} (n : H.length < 4)
    (get : ∀ x ∈ wires F, x &&& M = 0 → seeAt 2 x ≠ x → seeAt 2 x ≠ 0 →
      seeAt 2 x ∈ MC.Innovations.sums H) :
    ∀ x ∈ wires F, usedAt F 2 x → x &&& M = 0 → seeAt 2 x ≠ 0 → seeAt 2 x = x := by
  have fixed (x : Mask) (a : x ∈ wires F) (h : usedAt F 2 x)
      (b : seeAt 2 x ≠ x) (z : seeAt 2 x ≠ 0) : Flow.rest 2 x = Y := by
    have ns : x ∉ stage F := fun m => b (Lens.intact (by decide : 2 ∈ positions)
      ((stageInfo p.fr).2.2.1 _ m) z)
    have e : EitherZero Y (Flow.rest 2 x) :=
      Portals.span p (r:=2) (D:=EitherZero Y) ⟨.inl rfl,fun l r => xorClosed l r⟩
        (fun _ m => .inr (u _ m)) 2 (by decide) (by decide) _ a h ns
    exact e.resolve_left (nonsame b)
  intro x a h q z
  apply Classical.byContradiction
  intro b
  have e := fixed x a h b z
  have quiet : Y &&& M = 0 := by
    exact (residueOff (x:=x) disj e).mp q
  have one (y : Mask) (ma : y ∈ wires F) (v : usedAt F 2 y) (d : seeAt 2 y ≠ y) :
      seeAt 2 y ∈ MC.Innovations.sums H := by
    by_cases k : seeAt 2 y = 0
    · rw [k];exact MC.Innovations.zero _
    have r := fixed y ma v d k
    refine get y ma ?_ d k
    exact (residueOff (x:=y) disj r).mpr quiet
  have sub : MC.Innovations.sums (primary (col 2)) ⊆ MC.Innovations.sums H := by
    apply MC.Innovations.included
    intro t m
    obtain ⟨g,k,rfl⟩ := TwoHoles.hasGate p m
    obtain ⟨a1,a2⟩ := off g k m
    obtain ⟨w1,w2⟩ := Flow.parents p k
    obtain ⟨u1,u2⟩ := p.closed _ k 2 (by decide) (Routes.selected m)
    have t := Lens.dest (by decide : 2 ∈ positions) m
    rw [show val g = seeAt 2 g.1 ^^^ seeAt 2 g.2 from clip (x:=g.1) (y:=g.2) (w:=Lens.window 2) t]
    exact MC.Innovations.add (one _ w1 u1 a1) (one _ w2 u2 a2)
  have k := subLen (show (MC.Innovations.sums (primary (col 2))).Nodup by native_decide) sub
  rw [MC.Innovations.sumsize,MC.Innovations.sumsize,show (primary (col 2)).length = 4 by decide] at k
  exact (Nat.not_le_of_gt n) ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp k)

private theorem quietLow (x : Mask) :
    Triple.quiet x ↔ x &&& (stripe 0 ||| stripe 3 ||| stripe 7) = 0 := by
  simp only [Triple.quiet,Triple.act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',
    bne_eq_false_iff_eq,beq_iff_eq]
  bv_decide

theorem onlyLocalQuiet (p : Routes.Valid F) (l : F.length ≤ 76) (s : Plan88 F)
    (u : Bridge.DoubleEntry F 2 ∨ ∃ w Y, Bridge.Uniform F 2 w Y)
    (off : ∀ g ∈ F, val g ∈ primary (col 2) → Lens.seeAt 2 g.1 ≠ g.1 ∧ Lens.seeAt 2 g.2 ≠ g.2) :
    ∀ x ∈ wires F, Routes.usedAt F 2 x → Triple.quiet x → x &&& TwoHoles.in12 ≠ 0 →
      Lens.seeAt 2 x = x := by
  have arrival : ∃ Y, ∀ a ∈ arrivals F 2, signal F a = Y := by
    rcases u with ⟨a,e,_⟩|⟨w,Y,t⟩
    · refine ⟨signal F a,?_⟩
      intro d m
      rw [e] at m
      rw [List.mem_singleton.mp m]
    exact ⟨Y,t.imports⟩
  obtain ⟨Y,arr⟩ := arrival
  let H := (F.filter (mixed F)).map (seeAt 2 ∘ val)
  have n : H.length < 4 := by
    have m := (tightPlan p.ok l s).mixed
    rw [ShortCover.noisyCodes,List.length_map] at m
    rw [show H.length = (F.filter (mixed F)).length by simp [H]]
    omega
  intro x a v q z
  refine lowOutsideImpossible p arr (M:=stripe 0 ||| stripe 3 ||| stripe 7)
    (by decide) off n ?_ x a v ((quietLow _).mp q) ?_
  · intro y b r d k
    obtain ⟨g,h,rfl⟩ := LowFacts.mixedWire p b ((quietLow _).mpr r) d k
    exact Quotient.gen (List.mem_map_of_mem (f:=seeAt 2 ∘ val) h)
  rw [seeAt,show Lens.window 2 = TwoHoles.in12 by decide]
  exact z
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
