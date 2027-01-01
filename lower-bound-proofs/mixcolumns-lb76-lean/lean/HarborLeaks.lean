import HarborPatch
namespace MC.Cut.Strip.Harbor
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}
variable {l : Nat}
variable {Q : Bundle.Plan} {ρ : Mask → Mask} {E : Nat → Mask → Prop} {B : Nat → Nat}

def lost (F : List Gate) (g : Gate) (x : Mask) : Mask :=
  if omitArm F g x then x else 0

def leak (F : List Gate) (g : Gate) := lost F g g.1 ^^^ lost F g g.2

theorem Edit.delta (e : Edit F ρ) (m : g ∈ F) (n : val g ∉ stage F) :
    diff ρ (val g) = (diff ρ g.1 ^^^ diff ρ g.2) ^^^ leak F g := by
  have h (x) : arm F ρ g x = ρ x ^^^ lost F g x := by
    by_cases d : omitArm F g x
    · simp [arm,lost,d,e.stable _ d.1]
    simp [arm,lost,d]
  simp only [diff,e.rule _ m n,join,h,leak];unfold val;bv_decide

/-- Only the visible part of a deletion on the user's own paths
can contribute to its output corrections. -/
theorem Edit.spanAt (p : Valid F) (e : Edit F ρ) (u : i ∈ positions) (z : Space D)
    (k : ∀ g ∈ F, val g ∉ stage F → usedAt F i (val g) → D (seeAt i (leak F g)))
    (w : x ∈ wires F) (v : usedAt F i x) : D (seeAt i (diff ρ x)) := by
  have l (x) (m : x ∈ stage F) : D (seeAt i (diff ρ x)) := by
    simpa [diff,e.stable _ m,seeAt] using z.zero
  let P := fun x => usedAt F i x → D (seeAt i (diff ρ x))
  suffices P x from this v
  apply ancestors (P:=P) p.ok.1 _ _ w
  · exact fun _ m _ _ => l _ ((stageInfo p.fr).1 m)
  intro g m a b h
  by_cases n : val g ∈ stage F
  · exact l _ n
  obtain ⟨a1,b1⟩ := p.closed _ m _ u h
  have d (x y) : seeAt i (x ^^^ y) = seeAt i x ^^^ seeAt i y := by unfold seeAt;bv_decide
  rw [e.delta m n,d,d]
  exact z.add (z.add (a a1) (b b1)) (k _ m n h)

theorem Edit.outputSpan (p : Valid F) (e : Edit F ρ) (u : i ∈ positions) (z : Space D)
    (k : ∀ g ∈ F, val g ∉ stage F → usedAt F i (val g) → D (seeAt i (leak F g)))
    (m : x ∈ primary (col i)) : D (diff ρ x) := by
  have w := p.ok.2 _ ((Zones.zoneSeeds _ u).2.2 m)
  have a := e.spanAt p u z k w (selected m)
  have b := dest u m
  have c : seeAt i (ρ x) = ρ x := by
    by_cases n : x ∈ stage F
    · rw [e.stable _ n];exact b
    exact e.fits p w n i u (selected m)
  rwa [show seeAt i (diff ρ x) = diff ρ x from by
    unfold diff;unfold seeAt at b c ⊢;bv_decide] at a

theorem Edit.saves (p : Valid F) (_e : Edit F ρ) (v : a ∈ arrivals F r) :
    removed F ρ a.2 := by
  obtain ⟨m,u,_,d⟩ := arrival.mp v
  obtain ⟨t,y⟩ := bitOf d
  obtain ⟨_,_,z,w⟩ := (portBit p m u).mp y
  have k (x) (s : x ∈ stage F) (b : x.getLsbD t) : arm F ρ a.2 x = 0 := by
    apply if_pos;refine ⟨s,?_⟩
    intro f
    have v := congrArg (fun x : Mask => x.getLsbD t) (f _ (List.mem_filter.mp u).1 (used u))
    unfold awayAt at z;simp [seeAt,z,b] at v
  apply decide_eq_true;refine ⟨nonstage u,?_⟩
  rcases w with w|w
  · exact .inr (.inr (.inl (k _ w.1 w.2)))
  exact .inr (.inr (.inr (.inl (k _ w.1 w.2))))

theorem Edit.paidOnce (p : Valid F) (e : Edit F ρ)
    (L : List Spot) (h : (L.map Prod.snd).Nodup)
    (d : ∀ a ∈ L, ∃ r, a ∈ arrivals F r) : L.length ≤ savings F ρ := by
  rw [←List.length_map (f:=Prod.snd)]
  apply subLen h;intro g m
  obtain ⟨a,v,rfl⟩ := List.mem_map.mp m
  obtain ⟨r,u⟩ := d a v
  exact List.mem_filter.mpr ⟨(arrival.mp u).1,e.saves p u⟩

end
end MC.Cut.Strip.Harbor
