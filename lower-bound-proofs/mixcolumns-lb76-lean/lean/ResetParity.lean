import TwelveND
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
open Triple (act)
open MC.Dual Physical TwoHoles TwoGap
open Seventh (highOnly)
noncomputable section
variable {G : List Gate}

/-- The projection of every visible wire occurs as a root projection. -/
theorem rootOfVisible (p : Computes F) (m : x ∈ wires F) (q : ¬quiet x) :
    key x ∈ (base F).map key := by
  revert q
  apply ancestors p.1 (P:=fun y => ¬quiet y → key y ∈ (base F).map key) _ _ m
  · intro y j _ h
    exact List.mem_map_of_mem (List.mem_append_right _
      (List.mem_filter.mpr ⟨j,by simp [h]⟩))
  intro g j a b n
  by_cases i : incoming g
  · obtain ⟨e,_,t⟩ := edgeData i
    rw [e]
    unfold tail at t ⊢
    split at t <;> rename_i s
    · rw [if_pos s];exact b t
    rw [if_neg s];exact a t
  exact List.mem_map_of_mem (List.mem_append_left _
    (List.mem_map_of_mem (List.mem_filter.mpr ⟨j,by simp [n,i]⟩)))

private theorem projectHigh (v : Valid G)
    (s : ((G.filter charged).map val).Sublist (((F.filter charged).map val).map key)) :
    (G.filter highOnly).length ≤ (F.filter highOnly).length := by
  have test (g : Gate) : highOnly g ↔ charged g ∧ ¬act (val g) := by
    simp only [charged,Seventh.incoming,highOnly,Code.mix,Seventh.litQuiet]
    grind only
  have low : (G.filter highOnly).map val ⊆ ((F.filter highOnly).map val).map key := by
    intro y m
    obtain ⟨g,t,rfl⟩ := List.mem_map.mp m
    obtain ⟨k,j⟩ := List.mem_filter.mp t
    obtain ⟨a,b⟩ := (test _).mp j
    obtain ⟨z,c,d⟩ := List.mem_map.mp (s.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨k,a⟩)))
    obtain ⟨h,q,rfl⟩ := List.mem_map.mp c
    obtain ⟨u,w⟩ := List.mem_filter.mp q
    rw [←d,actKey] at b
    exact List.mem_map.mpr ⟨_,List.mem_map_of_mem (List.mem_filter.mpr
      ⟨u,(test h).mpr ⟨w,b⟩⟩),d⟩
  have nd : ((G.filter highOnly).map val).Nodup :=
    List.Nodup.sublist (List.filter_sublist.map val)
      (List.nodup_append.mp (wiresND v.fr)).1
  have := Sharing.length_le nd (fun _ h => low h)
  simpa only [List.length_map] using this

private theorem projectCount (v : Valid G)
    (s : ((G.filter charged).map val).Sublist (((F.filter charged).map val).map key)) :
    over F + (G.filter charged).length ≤ (F.filter charged).length := by
  let Y := inputs.filter (fun y => !Triple.quiet y)
  have eq : Y.map key = Y := by native_decide
  have nd : ((G.filter charged).map val ++ Y).Nodup :=
    List.Nodup.sublist (List.Sublist.append (List.filter_sublist.map val) List.filter_sublist) (wiresND v.fr)
  have incl : ((G.filter charged).map val ++ Y) ⊆ (base F).map key := by
    change _ ⊆ ((F.filter charged).map val ++ Y).map key
    rw [List.map_append,eq]
    exact (List.Sublist.append s (List.Sublist.refl Y)).subset
  have q := countExcess nd incl
  unfold over
  change ((G.filter charged).map val ++ Y).length + excess (base F) ≤
      ((F.filter charged).map val ++ Y).length at q
  simp only [List.length_append,List.length_map] at q
  omega

theorem resetList (p : Valid F) (cl : Clean F [5,6,7]) {V : Word} (n : V.Nodup)
    (h : V ⊆ (base F).map key) (a : ∀ y ∈ V, act y) :
    28 + V.length + excess (collapse (resetRoots F)) + TwoHoles.full F +
      (F.filter extEntry).length ≤ F.length := by
  have b := arbitraryClean p cl
  have u := resetFees F
  have w := liftedList ((F.filter reset).map val) n h a
  have id : (TwoHoles.bank F).length = Joint.paid F 1 + Joint.paid F 2 + (TwoHoles.spare F).length := by
    unfold TwoHoles.bank Joint.paid
    simp only [List.length_map,List.length_append]
  unfold LastPressure.pressure at b
  unfold TwoHoles.fees at u
  unfold TwoHoles.full resetRoots
  omega

/-- A cap at 34 distinct active keys makes the projected low-side
implementation tight, since eight of those keys are supplied by inputs. -/
theorem active34 (p : Valid F)
    (bound : ∀ V : Word, V.Nodup → V ⊆ (base F).map key → (∀ x ∈ V, act x) → V.length ≤ 34) :
    over F + 33 ≤ (F.filter charged).length ∧ 7 ≤ (F.filter highOnly).length ∧
    ∀ x ∈ wires F, act x → Shear.odd x = false := by
  obtain ⟨G,v,_,s⟩ := sub p
  obtain ⟨V,n,h,a,l,j⟩ := witnessLow v s
  have cost := bound _ n h a
  have := Triple.sixteen v
  have := Triple.extraCost G
  have := joint26 v
  have t : (G.filter Triple.helper).length ≤ 10 := by omega
  have hi := Shear.seven v t
  have q := projectCount v s
  rw [split_charge G] at q
  refine ⟨by omega,Nat.le_trans hi (projectHigh v s),?_⟩
  intro y m k
  have present : key y ∈ V := by
    apply Classical.byContradiction
    intro no
    have old := rootOfVisible p.ok m (by simp [Triple.quiet,k])
    have active : ∀ x ∈ key y::V, act x := by
      intro x b
      rcases List.mem_cons.mp b with rfl|b
      · rwa [actKey]
      exact a x b
    have bad := bound _ (List.nodup_cons.mpr ⟨no,n⟩)
      (List.cons_subset.mpr ⟨old,h⟩) active
    rw [List.length_cons] at bad
    omega
  have yv := Shear.even v.ok t (j present) (by rwa [actKey])
  have e : nib 7 (key y) = nib 7 y := by unfold key nib stripe;bv_decide
  unfold Shear.odd at yv
  rwa [e] at yv

/-- Equality in the extension count forces even stripe-7 parity on
all active wires in the original program. This does not require the
original program to have only ten helpers. -/
theorem resetParity (p : Valid F) (cl : Clean F [5,6,7])
    (sat : F.length ≤ 62 + excess (collapse (resetRoots F)) + TwoHoles.full F +
      (F.filter extEntry).length) :
    over F + 33 ≤ (F.filter charged).length ∧ 7 ≤ (F.filter highOnly).length ∧
    ∀ x ∈ wires F, act x → Shear.odd x = false := by
  apply active34 p
  intro V n h a
  have := resetList p cl n h a
  omega
end
end MC.Cut.Strip.Fold.Triad.Exterior
