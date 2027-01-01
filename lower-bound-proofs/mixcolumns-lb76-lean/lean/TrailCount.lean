import TrailEdge
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

theorem slotsDistinct (p : Valid F) : (slots F).Nodup := by
  have z : positions.Nodup := List.nodup_range
  unfold Lens.slots
  generalize positions = L at *
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp z
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨injMapND ((gatesND p.fr).filter _) (by simp),ih b,?_⟩
    intro u w v r e
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp w
    obtain ⟨j,l,q⟩ := List.mem_flatMap.mp r
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp q
    exact a ((Prod.mk.inj e).1.symm ▸ l)

theorem costSplit (F : List Gate) (c : Point) :
    (running F c).length + (earlyLost F c).length =
    ((slots F).filter fun a => decide (Early F c a)).length := by
  unfold running earlyLost
  generalize slots F = L
  induction L with
  | nil => simp
  | cons x L ih =>
    by_cases h : Early F c x <;> by_cases e : Lens.live F x.1 x.2 <;>
      simp [h,e] at ih ⊢ <;> omega

/-- Distinct live charges crossing the prefix consume distinct earlier
charges. Every remaining endpoint is covered by one projection loss. -/
theorem Good.cover (q : Good F c) : (ends F c).length ≤ (earlyLost F c).length := by
  let R := running F c
  have existsPrev : ∀ b, ∃ a : Spot, b ∈ R → Early F c a ∧ Sends F c.t a b := by
    intro b
    by_cases h : b ∈ R
    · obtain ⟨e,l⟩ := of_decide_eq_true (List.mem_filter.mp h).2
      obtain ⟨a,v⟩ := q.previous e l
      exact ⟨a,fun _ => v⟩
    exact ⟨b,fun m => (h m).elim⟩
  let f := fun b => Classical.choose (existsPrev b)
  have fprop (b) (m : b ∈ R) : Early F c (f b) ∧ Sends F c.t (f b) b :=
    Classical.choose_spec (existsPrev b) m
  have inR (b) (m : b ∈ R) := (of_decide_eq_true (List.mem_filter.mp m).2).1.1
  have nd : (R.map f ++ ends F c).Nodup := by
    refine List.nodup_append.mpr ⟨injMapND ((slotsDistinct q.ok).filter _) ?_,
      (slotsDistinct q.ok).filter _,?_⟩
    · intro b m d n e
      have y := fprop d n;rw [←e] at y
      exact q.unique y.1 (inR b m) (fprop b m).2 y.2
    intro u a v h r
    subst v
    obtain ⟨b,m,rfl⟩ := List.mem_map.mp a
    exact (of_decide_eq_true (List.mem_filter.mp h).2).2 ⟨b,inR b m,(fprop b m).2⟩
  have t := subLen nd (ys:=(slots F).filter fun a => decide (Early F c a)) (by
    intro x m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨b,r,rfl⟩ := List.mem_map.mp m
      have e := (fprop b r).1
      exact List.mem_filter.mpr ⟨slot e.2.2.1 e.2.2.2.1,decide_eq_true e⟩
    obtain ⟨l,h⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨l,decide_eq_true (of_decide_eq_true h).1⟩)
  rw [List.length_append,List.length_map,←costSplit] at t
  exact Nat.le_of_add_le_add_left t

end
end MC.Cut.Strip.Trail
