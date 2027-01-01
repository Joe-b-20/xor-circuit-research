import CollapseBase
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open Triple (act ext)
open MC.Dual
open Physical TwoGap

def richRoot (x : Mask) := !act x && ext x != 0
def richGate (g : Gate) := charged g && richRoot (val g)

private def dry (x : Mask) := !act x && ext x == 0

theorem actKey (x : Mask) : act (key x) = act x := by
  unfold act key
  rw [show x &&& (stripe 0 ||| stripe 3 ||| stripe 7) &&& (stripe 0 ||| stripe 3) =
    x &&& (stripe 0 ||| stripe 3) by bv_decide]

private theorem dryDistinct (nd : (R.map shapeKey).Nodup) :
    ((R.filter dry).map key).Nodup := by
  induction R with
  | nil => simp
  | cons x t ih =>
    obtain ⟨k,p⟩ := List.nodup_cons.mp nd
    rw [List.filter_cons];split
    · rename_i m
      apply List.nodup_cons.mpr
      refine ⟨?_,ih p⟩
      intro bad
      obtain ⟨y,q,e⟩ := List.mem_map.mp bad
      obtain ⟨h,z⟩ := List.mem_filter.mp q
      simp only [dry,Bool.and_eq_true,beq_iff_eq] at z m
      exact k (List.mem_map.mpr ⟨y,h,by simp only [shapeKey,e,m.2,z.2]⟩)
    exact ih p

private theorem costs (R : Word) :
    R.length = (R.filter dry).length + (R.filter act).length + (R.filter richRoot).length := by
  induction R with
  | nil => rfl
  | cons x t ih =>
    rw [List.filter_cons,List.filter_cons,List.filter_cons,List.length_cons]
    unfold dry richRoot at *
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    grind only [List.length_cons]

private theorem overlap {V : Word} (n : V.Nodup) (inc : V ⊆ R.map key)
    (a : ∀ x ∈ V, act x) :
    V.length + excess (collapse R) ≤ (R.filter act).length + (R.filter richRoot).length := by
  let Y := (collapse R).filter dry
  have nd : (V ++ Y.map key).Nodup := by
    refine List.nodup_append.mpr ⟨n,dryDistinct (collapseND R),?_⟩
    intro x m y j e
    obtain ⟨z,k,rfl⟩ := List.mem_map.mp j
    have h := a _ m
    rw [e,actKey] at h
    have t := (List.mem_filter.mp k).2
    simp [dry,h] at t
  have cover : V ++ Y.map key ⊆ (collapse R).map key := by
    intro x m
    rcases List.mem_append.mp m with t|t
    · obtain ⟨y,k,rfl⟩ := List.mem_map.mp (inc t)
      obtain ⟨z,i,h,_⟩ := coverage y k
      exact List.mem_map.mpr ⟨z,i,h.symm⟩
    exact (List.filter_sublist.map key).subset t
  have f := countExcess nd cover
  unfold Y at f
  rw [List.length_append,List.length_map] at f
  have := costs (collapse R)
  have := ((collapse_smaller R).filter act).length_le
  have := ((collapse_smaller R).filter richRoot).length_le
  omega

private theorem liveIff (g : Gate) : Triple.live g ↔ charged g ∧ act (val g) := by
  have k : act (val g) → ¬Triple.quiet (val g) := fun m => by simp [Triple.quiet,m]
  unfold Triple.live Triple.feed charged incoming
  grind only

theorem witnessLow {G : List Gate} (v : Valid G)
    (s : ((G.filter charged).map val).Sublist (((F.filter charged).map val).map key)) :
    ∃ V : Word, V.Nodup ∧ V ⊆ (base F).map key ∧ (∀ x ∈ V, act x) ∧
      V.length = (G.filter Triple.live).length + 8 ∧ V ⊆ wires G := by
  let V := (G.filter Triple.live).map val ++ inputs.filter act
  have nd : V.Nodup :=
    List.Nodup.sublist (List.Sublist.append (List.filter_sublist.map val) List.filter_sublist) (wiresND v.fr)
  have eq : (inputs.filter (fun y => !Triple.quiet y)).map key =
      inputs.filter (fun y => !Triple.quiet y) := by native_decide
  have incl : V ⊆ (base F).map key := by
    change _ ⊆ ((F.filter charged).map val ++ inputs.filter (fun y => !Triple.quiet y)).map key
    rw [List.map_append,eq]
    intro x m
    rcases List.mem_append.mp m with a|a
    · obtain ⟨g,k,rfl⟩ := List.mem_map.mp a
      obtain ⟨t,h⟩ := List.mem_filter.mp k
      exact List.mem_append_left _ (s.subset (List.mem_map_of_mem
        (List.mem_filter.mpr ⟨t,((liveIff g).mp h).1⟩)))
    exact List.mem_append_right _ ((by native_decide : inputs.filter act ⊆
      inputs.filter (fun y => !Triple.quiet y)) a)
  have active : ∀ x ∈ V, act x := by
    intro x m
    rcases List.mem_append.mp m with a|a
    · obtain ⟨g,k,rfl⟩ := List.mem_map.mp a
      exact ((liveIff g).mp (List.mem_filter.mp k).2).2
    exact (List.mem_filter.mp a).2
  refine ⟨V,nd,incl,active,?_,
    (List.Sublist.append (List.filter_sublist.map val) List.filter_sublist).subset⟩
  unfold V
  rw [List.length_append,List.length_map,show (inputs.filter act).length = 8 by native_decide]

private theorem lowCount (F : List Gate) :
    ((base F).filter act).length = (F.filter Triple.live).length + 8 := by
  change (((F.filter charged).map val ++ inputs.filter (fun y => !Triple.quiet y)).filter act).length = _
  rw [List.filter_append,List.length_append,
    show ((inputs.filter (fun y => !Triple.quiet y)).filter act).length = 8 by native_decide]
  suffices (((F.filter charged).map val).filter act).length = (F.filter Triple.live).length by omega
  induction F with
  | nil => rfl
  | cons g t ih =>
    rw [List.filter_cons,List.filter_cons]
    have h := liveIff g
    split <;> (try simp only [List.map_cons,List.filter_cons]) <;> grind only [List.length_cons]

private theorem richCount (F : List Gate) :
    ((base F).filter richRoot).length = (F.filter richGate).length := by
  change (((F.filter charged).map val ++ inputs.filter (fun y => !Triple.quiet y)).filter richRoot).length = _
  rw [List.filter_append,List.length_append,
    show ((inputs.filter (fun y => !Triple.quiet y)).filter richRoot).length = 0 by native_decide,Nat.add_zero]
  induction F with
  | nil => rfl
  | cons g t ih =>
    rw [List.filter_cons,List.filter_cons]
    split <;> (try simp only [List.map_cons,List.filter_cons]) <;> unfold richGate at * <;> grind only [List.length_cons]

theorem liftedList (J : Word) {V : Word} (n : V.Nodup) (h : V ⊆ (base F).map key)
    (a : ∀ x ∈ V, act x) :
    V.length + excess (collapse (J ++ base F)) ≤ (F.filter Triple.live).length + 8 +
      (F.filter richGate).length + (J.filter act).length + (J.filter richRoot).length := by
  have m : V ⊆ (J ++ base F).map key := by
    rw [List.map_append]
    exact fun _ k => List.mem_append_right _ (h k)
  have q := overlap n m a
  rw [List.filter_append,List.filter_append,List.length_append,List.length_append,
    lowCount,richCount] at q
  omega

/-- Allow extra roots. A low root is paid for in full, a high root
only if its extension to stripes 1, 2 and 4 is nonempty. -/
theorem liftedCost (p : Valid F) (J : Word) :
    26 + excess (collapse (J ++ base F)) ≤ (F.filter Triple.live).length +
      (F.filter richGate).length + (J.filter act).length + (J.filter richRoot).length := by
  obtain ⟨G,v,_,s⟩ := sub p
  obtain ⟨V,n,h,a,l,_⟩ := witnessLow v s
  have := liftedList J n h a
  have := joint26 v
  omega

/-- Only repeated live projections and interior high-only roots carrying
stripes 1, 2 or 4 can supply corrections after collapse. -/
theorem collapseCost (p : Valid F) :
    26 + excess (collapse (base F)) ≤ (F.filter Triple.live).length + (F.filter richGate).length := by
  simpa using liftedCost p []
end MC.Cut.Strip.Fold.Triad.Exterior
