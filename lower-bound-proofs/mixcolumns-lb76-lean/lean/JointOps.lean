import MergeAll

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports

variable {T W : List (Nib × Mask)} {U V : List Nib}

def pull (g : Gate) (T : List (Nib × Mask)) :=
  (hit (val g) T,g.1)::(hit (val g) T,g.2)::rest (val g) T

def liftW (g : Gate) (T W : List (Nib × Mask)) :=
  (hit (val g) T,g.1)::(hit (val g) T,g.2)::W

theorem liftBal (g : Gate) (eq : key g.1 = key g.2) (b : balanced W)
    (T : List (Nib × Mask)) : balanced (liftW g T W) := by
  intro x
  rw [liftW,observe,observe,eq,b]
  bv_decide

theorem liftMass (g : Gate) (m : mass W = 0)
    (T : List (Nib × Mask)) : mass (liftW g T W) = 0 := by
  unfold mass at *
  rw [liftW,observe,observe,m]
  bv_decide

private theorem addParents (g : Gate) (h : known W U) (sub : U ⊆ V)
    (c : cheap (hit (val g) T) V) : known (liftW g T W) V := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|k
  · exact c
  rcases List.mem_cons.mp k with rfl|t
  · exact c
  exact (h a t).imp_right (fun m => sub m)

/-- Replacing all requests at a used gate by their aggregate consumes one
request. A new signature can be necessary only if there were at least two. -/
private theorem payHit (g : Gate) (m : val g ∈ T.map Prod.snd) (h : known T U) :
    ∃ V, U ⊆ V ∧ cheap (hit (val g) T) V ∧
      V.length + (rest (val g) T).length + 1 ≤ U.length + T.length := by
  have e := (List.filter_append_perm (fun a : Nib × Mask => a.2 == val g) T).length_eq
  rw [List.length_append] at e
  change (atX (val g) T).length + (rest (val g) T).length = T.length at e
  by_cases c : cheap (hit (val g) T) U
  · obtain ⟨a,ha,ea⟩ := List.mem_map.mp m
    have k : a ∈ atX (val g) T := List.mem_filter.mpr ⟨ha,beq_iff_eq.mpr ea⟩
    have := List.length_pos_of_mem k
    exact ⟨U,List.Subset.refl _,c,by omega⟩
  have two : 2 ≤ (atX (val g) T).length := by
    apply Nat.le_of_not_gt
    intro small
    apply c
    rw [← massHit]
    exact smallCheap (fun _ w => h _ (List.mem_filter.mp w).1) small
  exact ⟨hit (val g) T::U,List.subset_cons_of_subset _ (List.Subset.refl _),
    Or.inr List.mem_cons_self,by rw [List.length_cons];omega⟩

theorem payPull (g : Gate) (m : val g ∈ T.map Prod.snd) (h : known T U) :
    ∃ V, U ⊆ V ∧ known (pull g T) V ∧
      V.length + (pull g T).length ≤ U.length + T.length + 1 := by
  obtain ⟨V,sub,c,pay⟩ := payHit g m h
  have k : known (rest (val g) T) U := fun _ w => h _ (List.mem_filter.mp w).1
  exact ⟨V,sub,addParents g k sub c,by rw [pull,List.length_cons,List.length_cons];omega⟩

theorem payLift (g : Gate) (m : val g ∈ T.map Prod.snd) (h : known T U) (j : known W U) :
    ∃ V, U ⊆ V ∧ known (rest (val g) T) V ∧ known (liftW g T W) V ∧
      V.length + (rest (val g) T).length + 1 ≤ U.length + T.length := by
  obtain ⟨V,sub,c,pay⟩ := payHit g m h
  exact ⟨V,sub,fun _ w => (h _ (List.mem_filter.mp w).1).imp_right (fun a => sub a),
    addParents g j sub c,pay⟩

end MC.Cut.Strip.Fold.Triad.Exterior
