import PortalsSuffix
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}

theorem noSibling (q : Good F c) (s : Sends F c.t (tip c) a)
    (v : val a.2 ^^^ val c.v ∈ stage F) (l : Sends F c.t a b') :
    ¬Sends F c.t (tip c) b' := by
  intro h
  have d : val a.2 ≠ val c.v := by
    intro n
    have e : a.2 = c.v := sameGate q.ok.fr q.mark.1 s.1 n
    have m : Child c.v a.2 := s.2.2.2.1
    rw [e] at m
    exact irreflexive q.ok q.mark.1 m
  have y : Child c.v b'.2 := h.2.2.2.1
  have w := l.2.2.2.1
  have k : val b'.2 = val a.2 ^^^ val c.v := by
    unfold Child at y w
    unfold val at *
    rcases y with y|y <;> rcases w with w|w <;> bv_decide
  exact nonstage h.2.1 (k.symm ▸ v)

/-- At the first fork, every arrival must carry its bit, including later arrivals. -/
theorem forkUniform (q : Good F c) (v : routedCost F ≤ 91) (w : ForkAt F c.t (tip c))
    (m : a ∈ arrivals F r) : (signal F a).getLsbD c.t := by
  obtain ⟨h,u,o,y⟩ := arrival.mp m
  by_cases e : a.2 ∈ Trail.front F c a.1
  · obtain ⟨t,j⟩ := bitOf y
    exact (portBit q.ok h u).mpr (singlePrefix q v w
      (List.mem_filter.mpr ⟨slot h u,decide_eq_true ⟨e,lostEntry q.ok ((portBit q.ok h u).mp j)⟩⟩))
  apply Classical.byContradiction;intro ne
  have n := Bool.eq_false_iff.mpr ne
  have k : a.2 ∈ Trail.back F c a.1 := by
    rw [q.decomp a.1] at h
    exact (List.mem_append.mp h).resolve_right e
  have l := (atFork q v w).2
  have y1 : ¬Trail.needed F c a.1 a.2 := by
    rcases quiet (c:=c) q.ok m n with ⟨_,_,z⟩|⟨_,_,z⟩ <;> simp [Trail.needed,z]
  have s := l a (List.mem_filter.mpr ⟨slot h u,decide_eq_true ⟨k,y1⟩⟩)
  obtain ⟨mk,b,st⟩ := childFacts q m n s
  obtain ⟨d,z⟩ := successor q.ok mk
  apply noSibling q s st z
  refine l d (List.mem_filter.mpr ⟨slot z.1 z.2.1,decide_eq_true ⟨childBack q u k z,?_⟩⟩)
  have y2 : image c d.1 (val a.2) = 0 := by
    have eq := placedView (val a.2) (nonstage u) d.1
    rw [z.2.2.2.2] at eq
    simpa only [Trail.image,Flow.shift,Flow.rest,Trail.offset,inRegion z,eq] using b
  rcases z.2.2.2.1 with e|e <;> rw [e] at y2 <;> simp [Trail.needed,y2]

end
end MC.Cut.Strip.Portals
