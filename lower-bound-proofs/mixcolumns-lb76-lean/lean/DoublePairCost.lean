import DoublePairSavings
import DoublePairGeom
namespace MC.Cut.Strip.Fold.Triad.Both
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r w : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {a b : Spot}

def key (F : List Gate) (x : Mask) (i : Nat) := if Hit F x i then x else 0

theorem Rewrite.correct (q : Data F X Y) (e : Rewrite F X Y ρ) (s : i ∈ positions)
    (m : x ∈ primary (col i)) :
    plane (key F X i) (key F Y i) (Harbor.diff ρ x) := by
  let D := plane (key F X i) (key F Y i)
  have sp : Space D := planeSpace _ _
  have vis := dest s m
  have w := q.ok.ok.2 _ ((Zones.zoneSeeds _ s).2.2 m)
  have u : usedAt F i x := selected m
  let A := fun z => ¬base F X Y z → usedAt F i z → D (seeAt i z ^^^ ρ z)
  by_cases st : base F X Y x
  · simpa [Harbor.diff,e.stable _ st] using sp.zero
  suffices A x by
    have r := this st u
    rw [vis] at r
    simpa [Harbor.diff,BitVec.xor_comm] using r
  apply ancestors (P:=A) q.ok.ok.1 _ _ w
  · exact fun _ o _ n => (n (.inl ((stageInfo q.ok.fr).1 o))).elim
  intro g mg a b n v
  rw [e.rule _ mg n,merge]
  by_cases rep : g.1 = g.2
  · simpa [val,rep,seeAt] using sp.zero
  have act (z) (side : z = g.1 ∨ z = g.2) (l : A z) (uz : usedAt F i z) :
      D (seeAt i z ^^^ edge F X Y ρ g z) := by
    unfold edge;split
    next o =>
      rw [show seeAt i z ^^^ 0 = seeAt i z by bv_decide]
      have d := o.1.resolve_left (fun st => o.2 (q.only _ mg n _ side st))
      rcases q.split _ s _ d uz with r|r
      · rw [r];exact sp.zero
      have c : Hit F z i := ⟨r,g,mg,rep,v,side,o.2⟩
      rw [r]
      rcases d with rfl|rfl
      · exact .inr (.inl (if_pos c).symm)
      exact .inr (.inr (.inl (if_pos c).symm))
    next o =>
      by_cases t : base F X Y z
      · have f : Fits F (val g) z := Classical.byContradiction fun k => o ⟨t,k⟩
        simpa [f _ s v,e.stable _ t] using sp.zero
      exact l t uz
  obtain ⟨ua,ub⟩ := q.ok.closed _ mg _ s v
  have eq : seeAt i (val g) ^^^ (edge F X Y ρ g g.1 ^^^ edge F X Y ρ g g.2) =
      (seeAt i g.1 ^^^ edge F X Y ρ g g.1) ^^^ (seeAt i g.2 ^^^ edge F X Y ρ g g.2) := by
    unfold val seeAt;bv_decide
  rw [eq];exact sp.add (act _ (.inl rfl) a ua) (act _ (.inr rfl) b ub)

theorem Rewrite.bill (q : Data F X Y) (e : Rewrite F X Y ρ) (a : Source F X u v)
    (b : Source F Y j k) :
    88 + save F X Y ρ ≤ F.length + sum2 (bothSee u v j k) (bothSee j k u v) := by
  obtain ⟨P,build,sx,sy,haveAll,bound⟩ := e.allocation q
  let B := fun i => fee2 (bothSee u v j k i) (bothSee j k u v i)
  suffices ∀ i ∈ positions, Makes (Bundle.stock P i) i (B i) by
    have h := build.finishOn (B:=B) (S:=Bundle.stock P) (fun _ _ => List.Subset.refl _) this
    change 88 + save F X Y ρ ≤ F.length + (positions.map B).sum
    omega
  intro i s
  have has (x) (m : x ∈ primary (col i)) : ρ x ∈ Bundle.stock P i := by
    by_cases t : base F X Y x
    · rw [e.stable _ t]
      rcases t with m|rfl|rfl
      · exact here P i (List.mem_cons_of_mem _ (build.cover m))
      · exact sx _ s (dest s m)
      exact sy _ s (dest s m)
    have w := q.ok.ok.2 _ ((Zones.zoneSeeds _ s).2.2 m)
    exact (haveAll _ w t).localAt _ s (selected m)
  have avail (x) (h : Supplied P x) : key F x i ∈ Bundle.stock P i := by
    unfold key;split
    next c => exact h _ s c.1
    exact here P i List.mem_cons_self
  exact patchPlane s has (fun _ m => e.correct q s m) (avail _ sx) (avail _ sy)
    (fun d => if_neg fun t => d (q.pay a b s t))
    (fun d => if_neg fun t => d (q.flip.pay b a s t))

/-- A circuit with exactly two double entries costs at least 78 gates. -/
theorem noDoubles (p : Valid F) (l : F.length ≤ 77)
    (cov : ∀ j, ∀ c ∈ arrivals F j, j = r ∨ j = s)
    (x : DoubleEntry F r) (y : DoubleEntry F s) : False := by
  obtain ⟨g,a⟩ := x;obtain ⟨h₀,b⟩ := y
  have d := prepare p (RankEdit.Pair.rank77 p l) cov a b
  obtain ⟨u,v,h⟩ := d.sx
  obtain ⟨j,k,m⟩ := d.sy
  obtain ⟨ρ,e⟩ := rewriteExists (X:=val g.2) (Y:=val h₀.2) p
  have z := e.bill d h m
  have w := e.two d
  have cost := jointCost _ h.up _ h.vp _ m.up _ m.vp h.ne m.ne
  omega

end
end MC.Cut.Strip.Fold.Triad.Both
