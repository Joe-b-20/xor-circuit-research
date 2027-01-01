import TrailAccess
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

theorem wants (m : g ∈ back F c j) (u : j ∈ usesAt F g) (h : x = g.1 ∨ x = g.2) :
    Demand F c j x :=
  fun e => ⟨(j,g),m,u,(restBit.mp e).1,h,rfl⟩

theorem combine (F : List Gate) (c : Point) (j : Nat) (g : Gate) (G : List Gate) :
    finish F c j (g::G) =
    if privateAt F j g && needed F c j g then
      (image c j g.1,image c j g.2) :: finish F c j G else finish F c j G := by
  rw [finish,List.filter_cons];split <;> rfl

theorem Good.replay (q : Good F c) (s : j ∈ positions) (z : Access F c j)
    (a : G ⊆ back F c j) (w : wellFormed (G ++ front F c j)) :
    containsAll (init F c j) (finish F c j G) ∧
    ∀ x ∈ wires (G ++ front F c j), usedAt F j x → Demand F c j x →
      image c j x ∈ (finish F c j G).map val ++ init F c j := by
  induction G with
  | nil => exact ⟨True.intro,fun _ m => z _ (.inr m)⟩
  | cons g G ih =>
    obtain ⟨m,r⟩ := List.cons_subset.mp a
    obtain ⟨⟨u1,u2⟩,t⟩ := wf_cons.mp w
    obtain ⟨k,v⟩ := ih r t
    have e : image c j (val g) = image c j g.1 ^^^ image c j g.2 := shiftXor _ _ _ _
    have both (p : j ∈ usesAt F g) := q.ok.closed _ ((q.dom _).1 m) j s (used p)
    have l (p : j ∈ usesAt F g) := v _ u1 (both p).1 (wants m p (.inl rfl))
    have b (p : j ∈ usesAt F g) := v _ u2 (both p).2 (wants m p (.inr rfl))
    rw [combine];split
    next y =>
      have p : j ∈ usesAt F g := List.mem_filter.mpr ⟨s,(Bool.and_eq_true_iff.mp y).1⟩
      refine ⟨⟨l p,b p,k⟩,?_⟩
      intro x d o h
      rw [List.map_cons,List.cons_append]
      rcases List.mem_cons.mp d with rfl|d
      · exact List.mem_cons.mpr (.inl e)
      exact List.mem_cons_of_mem _ (v _ d o h)
    next y =>
      refine ⟨k,?_⟩
      intro x d o h
      rcases List.mem_cons.mp d with rfl|d
      · by_cases bb : val g ∈ box (stage F) j F
        · exact List.mem_append_right _ (z _ (.inl bb) o h)
        have pr : privateAt F j g := by simp [privateAt,o,bb]
        have p : j ∈ usesAt F g := List.mem_filter.mpr ⟨s,pr⟩
        by_cases l1 : image c j g.1 = 0
        · simpa [e,l1] using b p
        by_cases l2 : image c j g.2 = 0
        · simpa [e,l2] using l p
        by_cases l3 : image c j (val g) = 0
        · rw [l3];exact List.mem_append_right _ (zeroInit _ _ _)
        have h1 : image c j (val g) ∈ stage F := by
          apply Classical.byContradiction;intro n
          exact y (by simp [pr,needed,n];exact ⟨⟨l1,l2⟩,l3⟩)
        exact List.mem_append_right _ (baseInit h1 _ _)
      exact v _ d o h

theorem Good.group (q : Good F c) (s : j ∈ positions) (l : c.i ≤ j) :
    containsAll (Bundle.supply (build F c) j) ((build F c).run j) ∧ ReadyAt F c j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have z := q.access s l (fun d lt => (ih (j-1) (by omega) (prevPlain d).2 (by omega)).2)
    have w : wellFormed (back F c j ++ front F c j) := by rw [←q.decomp];exact q.ok.ok.1
    obtain ⟨a,b⟩ := q.replay s z (List.Subset.refl _) w
    refine ⟨Supply.appendRun (q.startReady s) a,?_⟩
    intro x m u t
    have y := b x (by rw [←q.decomp];exact m) u t
    change image c j x ∈ (finish F c j (back F c j) ++ start F c j).map val ++ _
    rw [List.map_append,List.append_assoc];exact y

theorem Good.planOK (q : Good F c) : Bundle.Valid (build F c) := by
  refine ⟨q.ok.ok.1,q.ok.fr,?_,?_⟩
  · intro j s
    by_cases l : j < c.i
    · rw [prior _ _ l,oldSupply _ _ (Nat.le_of_lt l)]
      exact (validPlan q.ok).ready j s
    exact (q.group s (by omega)).1
  intro j s x m
  by_cases l : j < c.i
  · rw [Bundle.stock,prior _ _ l,oldSupply _ _ (Nat.le_of_lt l)]
    exact (validPlan q.ok).out j s m
  have v : Demand F c j x := by
    intro u
    obtain ⟨a,b⟩ := restBit.mp u
    rw [offTarget s a m] at b;contradiction
  have h := (q.group s (by omega)).2 _ (q.ok.ok.2 _ ((Zones.zoneSeeds _ s).2.2 m)) (selected m) v
  simpa [image,Flow.shift,Flow.rest,dest s m] using h

end
end MC.Cut.Strip.Trail
