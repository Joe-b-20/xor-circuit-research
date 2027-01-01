import FoldSavings
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}

open Classical

theorem noChange (p : Valid F) (e : Edit F ρ) (h : affected F = [r]) (s : i ∈ positions)
    (z : ∀ a ∈ arrivals F r, usedAt F i (val a.2) → seeAt i (signal F a) = 0) :
    damages ρ i = 0 := by
  have k (x) (m : x ∈ primary (col i)) : Harbor.diff ρ x = 0 := by
    apply e.outputSpan p s (D:=fun y => y = 0) ⟨rfl,by rintro _ _ rfl rfl;simp⟩ _ m
    intro g w n u
    by_cases a : leak F g = 0
    · simp [a,seeAt]
    obtain ⟨j,l,d⟩ := erasedAt p h w n a
    rw [←d];exact z _ l u
  suffices wrong ρ i = [] by rw [damages,this];rfl
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x m;obtain ⟨v,w⟩ := List.mem_filter.mp m
  have a := k _ v;unfold Harbor.diff at a
  exact bne_iff_ne.mp w (by bv_decide)

theorem mixed81 (p : Valid F) (h : affected F = [r]) (v : arrivals F r = [a])
    (n : signal F a ∉ stage F) : 81 ≤ F.length := by
  have m : a ∈ arrivals F r := by simp [v]
  obtain ⟨y,b,_,nz⟩ := arrival.mp m
  obtain ⟨eq,l,k,_⟩ := importedValue p m n
  have ns : ¬singleLane (val a.2) := fun z => nonstage b (keepAll y l k z p.ok.1 p.fr)
  obtain ⟨s,t,d⟩ := twoStage p y (nonstage b) l k
  have q : Portals.Profile F r s t (EitherZero (val a.2)) :=
    ⟨p,h,d,by simp only [v,List.mem_singleton];rintro _ rfl;exact .inr eq⟩
  obtain ⟨ρ,e⟩ := editExists p
  have price := Ripple.planePrice p e h l k ns (by
    simp only [v,List.mem_singleton];rintro _ rfl;exact .inr (.inr (.inr eq)))
  obtain ⟨j,c⟩ := (Ripple.ordinaryStrict p r).consumer (Ripple.mixedRoot p m n).1
  have w : 2 ≤ savings F ρ := by
    have ne : a.2 ≠ j.2 := by
      intro z;have u := c.2.1;rw [←z] at u;exact irreflexive p y u
    exact subLen (show [a.2,j.2].Nodup by simp [ne])
      (show [a.2,j.2] ⊆ F.filter (removed F ρ) by
        have u := List.mem_filter.mpr ⟨y,e.saves p m⟩
        have r1 := List.mem_filter.mpr ⟨c.1.1,Ripple.freeChild (Ripple.vanish p e m n) c⟩
        simp only [List.cons_subset,List.nil_subset,and_true];exact ⟨u,r1⟩)
  have full (i) (u : i ∈ positions) (o : damages ρ i ≠ 0) :
      seeAt i (val a.2) = val a.2 := by
    apply Classical.byContradiction;intro f
    apply o;apply noChange p e h u
    intro j b1 k1;rw [v,List.mem_singleton] at b1;subst j
    rw [eq]
    by_cases b2 : Portals.dark r s t i
    · exact d.off u (.inr rfl) (Bool.and_eq_true_iff.mp b2).2
    exact (f (q.clear u b2 (tailVal (List.mem_map_of_mem y)) k1 (nonstage b))).elim
  have damage : Ripple.changed ρ ≤ 8 := by
    by_cases z : ∃ i ∈ positions, damages ρ i ≠ 0
    · obtain ⟨i,u,o⟩ := z
      have table : ∀ i ∈ positions,
          (positions.map fun j => if block i = block j then 4 else 0).sum ≤ 8 := by native_decide
      apply Nat.le_trans _ (table _ u)
      apply sumBound;intro j t1
      split
      · exact wrongSize ρ t1
      next a1 =>
        apply Nat.le_of_eq;apply Classical.byContradiction;intro a2
        have k1 := Flow.overlap u t1 a1 (full _ t1 a2)
        rw [full _ u o] at k1;exact ns k1
    apply Nat.le_trans _ (show (positions.map fun _ => 0).sum ≤ 8 by decide)
    apply sumBound;intro i u
    exact Nat.le_of_eq (Classical.byContradiction fun l => z ⟨i,u,l⟩)
  omega

end
end MC.Cut.Strip.Fold
