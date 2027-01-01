import CrossingCertificate
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open Seventh TwoGap
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
variable {F G L : List Gate} {g : Gate} {x y z : Mask}

/-- Reattach the quiet coordinates of all AES outputs to an arbitrary
    projected circuit. No new gate is charged during this operation. -/
theorem restoreVisible (p : Valid F) (wk : containsAll (0::inputs) L)
    (keys : ∀ x ∈ outputs, key x ∈ wires0 L) :
    ∃ G, Valid G ∧ (G.filter charged).Sublist (L.filter charged) := by
  obtain ⟨c,d⟩ := run (~~~activeBits) (by native_decide) p.ok.1
  let U := L ++ F.map (part (~~~activeBits))
  have f (A : List Mask) (s : A ⊆ outputs) : containsAll (0 :: inputs) (A.map finish ++ U) := by
    induction A with
    | nil => change containsAll (0 :: inputs) U; unfold U; exact splice wk c
    | cons x A ih =>
      obtain ⟨h,t⟩ := List.cons_subset.mp s
      have p1 := keys _ h
      have p2 := d _ (p.ok.2 _ h)
      have incl (x : Mask) (v : x ∈ wires0 L ∨
          x ∈ wires0 (F.map (part (~~~activeBits)))) : x ∈ wires0 (A.map finish ++ U) := by
        simp only [wires0,U,List.map_append,List.mem_append] at v ⊢
        grind only
      exact ⟨incl _ (.inl p1),incl _ (.inr p2),ih t⟩
  have o : outputs ⊆ wires0 (outputs.map finish ++ U) := by
    intro x h
    apply List.mem_append.mpr
    apply Or.inl
    exact List.mem_map.mpr ⟨finish x,List.mem_append.mpr (.inl (List.mem_map_of_mem h)),done_val x⟩
  obtain ⟨G,w,r,_,s⟩ := Core.assembleSub (f outputs (List.Subset.refl _)) o
  have t := s.filter charged
  obtain ⟨a,b⟩ := clean F
  unfold U at t
  rw [List.filter_append,a,List.nil_append,List.filter_append,b,List.append_nil] at t
  exact ⟨G,⟨w,r⟩,t⟩

/-- Restore a projection up to a single mask K. Only genuinely displaced
    visible output keys other than K itself need a correction. -/
theorem restoreKeyList {K : Mask} {f : Mask → Mask} {L : List Gate}
    (p : Valid F) (wk : containsAll (0::inputs) L) (hit : K ∈ wires0 L)
    (fin : ∀ x ∈ outputs, ¬Triple.quiet x → f x ∈ wires0 L ∧
      (f x = key x ∨ f x = key x ^^^ K)) :
    ∃ G, Valid G ∧ (G.filter charged).Sublist
      ((((outputs.filter (fun x => !Triple.quiet x && key x != K && f x != key x)).map
        (fun x => ((f x,K) : Gate))) ++ L).filter charged) := by
  let A := outputs.filter (fun x => !Triple.quiet x && key x != K && f x != key x)
  let fix := fun x : Mask => ((f x,K) : Gate)
  have incl (W : List Mask) : wires0 L ⊆ wires0 (W.map fix ++ L) := by
    simp only [wires0,List.map_append,List.append_assoc]
    intro x m
    exact List.mem_append.mpr (.inr m)
  have runFix (W : List Mask) (s : W ⊆ A) : containsAll (0::inputs) (W.map fix ++ L) := by
    induction W with
    | nil => exact wk
    | cons x W ih =>
      obtain ⟨h,t⟩ := List.cons_subset.mp s
      obtain ⟨m,g⟩ := List.mem_filter.mp h
      have n : ¬Triple.quiet x := by
        intro q
        simp [q] at g
      exact ⟨incl W (fin _ m n).1,incl W hit,ih t⟩
  have keys (x : Mask) (m : x ∈ outputs) : key x ∈ wires0 (A.map fix ++ L) := by
    by_cases q : Triple.quiet x
    · rw [(keyZero _).mp q]
      exact incl A (List.mem_append.mpr (.inr List.mem_cons_self))
    by_cases e : key x = K
    · rw [e];exact incl A hit
    obtain ⟨i,r⟩ := fin _ m q
    by_cases u : f x = key x
    · rw [←u];exact incl A i
    have j : x ∈ A := List.mem_filter.mpr ⟨m,by simp [q,e,u]⟩
    have eq : val (fix x) = key x := by
      change f x ^^^ K = key x
      rw [r.resolve_left u]
      bv_decide
    exact List.mem_append.mpr (.inl (List.mem_map.mpr
      ⟨fix x,List.mem_append.mpr (.inl (List.mem_map_of_mem j)),eq⟩))
  exact restoreVisible p (runFix A (List.Subset.refl _)) keys

theorem restoreKeyTrace {K : Mask} {f : Mask → Mask} {L : List Gate}
    (p : Valid F) (wk : containsAll (0::inputs) L) (hit : K ∈ wires0 L)
    (fin : ∀ x ∈ outputs, ¬Triple.quiet x → f x ∈ wires0 L ∧
      (f x = key x ∨ f x = key x ^^^ K)) :
    ∃ G, Valid G ∧
      (∀ g ∈ G.filter charged, g ∈ L ∨ ∃ x ∈ outputs, val g = key x) ∧ (G.filter charged).length ≤ L.length +
      (outputs.filter (fun x => !Triple.quiet x && key x != K && f x != key x)).length := by
  let A := outputs.filter (fun x => !Triple.quiet x && key x != K && f x != key x)
  let fix := fun x : Mask => ((f x,K) : Gate)
  obtain ⟨G,v,s⟩ := restoreKeyList p wk hit fin
  refine ⟨G,v,?_,Nat.le_trans s.length_le (Nat.le_trans (List.length_filter_le _ _) ?_)⟩
  · intro g j
    rcases List.mem_append.mp (List.mem_filter.mp (s.subset j)).1 with r|r
    · obtain ⟨x,m,rfl⟩ := List.mem_map.mp r
      obtain ⟨t,w⟩ := List.mem_filter.mp m
      have q : ¬Triple.quiet x := by intro h;simp [h] at w
      have n : f x ≠ key x := by intro e;simp [e] at w
      refine .inr ⟨x,t,?_⟩
      change f x ^^^ K = key x
      rw [(fin _ t q).2.resolve_left n]
      bv_decide
    exact .inl r
  rw [List.length_append,List.length_map,Nat.add_comm]
  exact Nat.le_refl _

theorem restoreKey {K : Mask} {f : Mask → Mask} {L : List Gate}
    (p : Valid F) (wk : containsAll (0::inputs) L) (hit : K ∈ wires0 L)
    (fin : ∀ x ∈ outputs, ¬Triple.quiet x → f x ∈ wires0 L ∧
      (f x = key x ∨ f x = key x ^^^ K)) :
    ∃ G, Valid G ∧ (G.filter charged).length ≤ L.length +
      (outputs.filter (fun x => !Triple.quiet x && key x != K && f x != key x)).length := by
  obtain ⟨G,v,_,s⟩ := restoreKeyTrace p wk hit fin
  exact ⟨G,v,s⟩
end
end MC.Cut.Strip.Fold.Triad.Exterior
