import OddClean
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
open TwoHoles (in12 aux2)
variable {K : Mask} {c : Mask → Bool} {G : List Gate}

/-- Equality of the two repeat counts leaves every distinct root shape. -/
theorem exactShapes (e : excess (collapse R) = excess R) : (R.map shapeKey).Nodup := by
  induction R with
  | nil => simp
  | cons x xs ih =>
    rw [collapse] at e
    split at e
    · rename_i s
      obtain ⟨y,m,q⟩ := List.mem_map.mp s
      have k : key x ∈ xs.map key := List.mem_map.mpr ⟨y,m,congrArg Prod.fst q⟩
      rw [excess,if_pos k] at e
      have := excessSub (collapse_smaller xs)
      omega
    rename_i n
    rw [excess,excess] at e
    have sub := ((collapse_smaller xs).map key).subset
    have := excessSub (collapse_smaller xs)
    apply List.nodup_cons.mpr
    refine ⟨n,ih ?_⟩
    split at e
    · rename_i m;rw [if_pos (sub m)] at e;omega
    omega

private def dryHigh (x : Mask) := !act x && ext x == 0

private theorem dryND (nd : (R.map shapeKey).Nodup) :
    ((R.filter dryHigh).map key).Nodup := by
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
      simp only [dryHigh,Bool.and_eq_true,beq_iff_eq] at z m
      exact k (List.mem_map.mpr ⟨y,h,by simp only [shapeKey,e,m.2,z.2]⟩)
    exact ih p

private theorem dryCount (F : List Gate) :
    ((base F).filter dryHigh).length + (F.filter Triple.live).length +
      (F.filter richGate).length = (F.filter charged).length + 4 := by
  change (((F.filter charged).map val ++ inputs.filter (fun x => !quiet x)).filter dryHigh).length + _ + _ = _
  rw [List.filter_append,List.length_append,
      show ((inputs.filter (fun x => !quiet x)).filter dryHigh).length = 4 by native_decide]
  induction F with
  | nil => simp
  | cons g F ih =>
    have live : Triple.live g ↔ charged g ∧ act (val g) := by
      have k : act (val g) → ¬quiet (val g) := fun m => by simp [quiet,m]
      unfold Triple.live Triple.feed charged incoming
      grind only
    have rich : richGate g ↔ charged g ∧ ¬act (val g) ∧ ext (val g) ≠ 0 := by
      simp only [richGate,richRoot,Bool.and_eq_true,bne_iff_ne];simp
    have dry : dryHigh (val g) ↔ ¬act (val g) ∧ ext (val g) = 0 := by
      simp only [dryHigh,Bool.and_eq_true,beq_iff_eq];simp
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    split <;> (try simp only [List.map_cons,List.filter_cons]) <;> grind only [List.length_cons]

private theorem baseVis (m : x ∈ base F) : x ∈ wires F ∧ ¬quiet x := by
  rcases List.mem_append.mp m with l|r
  · obtain ⟨g,j,rfl⟩ := List.mem_map.mp l
    obtain ⟨m,u⟩ := List.mem_filter.mp j
    exact ⟨List.mem_append_left _ (List.mem_map_of_mem m),by simpa using (Bool.and_eq_true_iff.mp u).1⟩
  obtain ⟨j,t⟩ := List.mem_filter.mp r
  exact ⟨List.mem_append_right _ j,by simpa using t⟩

/-- The number of discarded shapes is exactly the drop in the key excess. -/
theorem collapseSize (R : Word) :
    (collapse R).length + excess R = R.length + excess (collapse R) := by
  induction R with
  | nil => simp [collapse,excess]
  | cons x t ih =>
    have k : key x ∈ (collapse t).map key ↔ key x ∈ t.map key := by
      refine ⟨fun m => ((collapse_smaller t).map key).subset m,?_⟩
      intro m
      obtain ⟨y,j,e⟩ := List.mem_map.mp m
      obtain ⟨z,h,v,_⟩ := coverageFull y j
      exact List.mem_map.mpr ⟨_,h,v.symm.trans e⟩
    rw [collapse,excess,List.length_cons]
    split
    · rename_i s
      obtain ⟨y,m,q⟩ := List.mem_map.mp s
      have a : key x ∈ t.map key := List.mem_map.mpr ⟨y,m,congrArg Prod.fst q⟩
      rw [if_pos a]
      omega
    rw [excess,List.length_cons]
    by_cases b : key x ∈ t.map key
    · rw [if_pos b,if_pos (k.mpr b)]
      omega
    rw [if_neg b,if_neg (fun e => b (k.mp e))]
    omega

private theorem keepDry (ch : Character c)
    (avail : ∀ y ∈ wires F, ¬quiet y → tilt K c y ∈ wires0 G)
    (sub : R ⊆ base F) (nd : ((R.filter dryHigh).map key).Nodup) :
    (R.filter dryHigh).length ≤ (G.filter fun g => !act (val g)).length + 4 := by
  let Y := (R.filter dryHigh).map key
  let B := inputs.filter (fun x => !quiet x && !act x)

  have incl : Y ⊆ (G.filter (fun g => !act (val g))).map val ++ B := by
    intro z m
    obtain ⟨x,j,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,b⟩ := List.mem_filter.mp j
    obtain ⟨w,v⟩ := baseVis (sub a)
    have d : act (key x) = false := by rw [actKey];simpa using (Bool.and_eq_true_iff.mp b).1
    have e : ext x = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp b).2
    have test : x &&& in12 = 0 := by
      unfold ext stripe at e
      unfold in12 stripe
      bv_decide
    have q := avail x w v
    rw [tilt,if_neg (by simp [ch.support _ test])] at q
    have nz : key x ≠ 0 := fun u => v ((keyZero _).mpr u)
    rcases List.mem_append.mp q with l|r
    · obtain ⟨g,j,t⟩ := List.mem_map.mp l
      exact List.mem_append_left _ (List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨j,by simp [t,d]⟩,t⟩)
    have k : ¬quiet (key x) := by
      rw [keyZero,show key (key x) = key x by unfold key;bv_decide]
      exact nz
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨(List.mem_cons.mp r).resolve_left nz,by simp [d,k]⟩)
  have sz := Sharing.length_le nd (fun _ m => incl m)
  unfold Y at sz
  rw [List.length_append,List.length_map,List.length_map,show B.length = 4 by unfold B;native_decide] at sz
  exact sz

theorem reserveHigh (eq : effective F = over F) (ch : Character c)
    (avail : ∀ y ∈ wires F, ¬quiet y → tilt K c y ∈ wires0 G) :
    (F.filter charged).length ≤ (F.filter Triple.live).length + (F.filter richGate).length +
      (G.filter fun g => !act (val g)).length := by
  have := keepDry ch avail (List.Subset.refl _) (dryND (exactShapes eq))
  have := dryCount F
  omega

#print axioms reserveHigh

theorem reserveHighSlack (ch : Character c)
    (avail : ∀ y ∈ wires F, ¬quiet y → tilt K c y ∈ wires0 G) :
    (F.filter charged).length + effective F ≤
      (F.filter Triple.live).length + (F.filter richGate).length +
      (G.filter fun g => !act (val g)).length + over F := by
  have a := keepDry ch avail (collapse_sub (base F)) (dryND (collapseND _))
  have q := collapseSize (base F)
  have b := ((collapse_smaller (base F)).filter (fun x => !dryHigh x)).length_le
  have d (T : Word) := (List.filter_append_perm dryHigh T).length_eq
  have r := d (base F)
  have s := d (collapse (base F))
  rw [List.length_append] at r s
  have := dryCount F
  unfold over effective
  omega

/-- The only possible loss in the dry-root bound is the occurrence of
    two distinct high-only roots with the same key and zero extension. -/
theorem reserveHighOrDry (p : Valid F) (ch : Character c)
    (avail : ∀ y ∈ wires F, ¬quiet y → tilt K c y ∈ wires0 G) :
    (F.filter charged).length ≤ (F.filter Triple.live).length + (F.filter richGate).length +
      (G.filter fun g => !act (val g)).length ∨
    ∃ x ∈ base F, ∃ y ∈ base F, x ≠ y ∧ key x = key y ∧ ¬act x ∧ ¬act y ∧
      ext x = 0 ∧ ext y = 0 := by
  by_cases h : (F.filter charged).length ≤ (F.filter Triple.live).length + (F.filter richGate).length +
      (G.filter fun g => !act (val g)).length
  · exact .inl h
  right
  apply Classical.byContradiction
  intro none
  have m : (base F).Nodup := List.Nodup.sublist
    (List.Sublist.append (List.filter_sublist.map val) List.filter_sublist) (MC.Dual.wiresND p.fr)
  have nd : (((base F).filter dryHigh).map key).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (m.filter dryHigh)
    intro a b ma mb d e
    obtain ⟨u,s⟩ := List.mem_filter.mp ma
    obtain ⟨v,t⟩ := List.mem_filter.mp mb
    simp only [dryHigh,Bool.and_eq_true,beq_iff_eq] at s t
    exact none ⟨_,u,_,v,d,e,by simpa using s.1,by simpa using t.1,s.2,t.2⟩
  have := keepDry ch avail (List.Subset.refl _) nd
  have := dryCount F
  omega

#print axioms reserveHighSlack
#print axioms reserveHighOrDry
end MC.Cut.Strip.Fold.Triad.Exterior
