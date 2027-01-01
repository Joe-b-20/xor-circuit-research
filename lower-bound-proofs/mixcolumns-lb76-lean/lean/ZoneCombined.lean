import ZoneFourth
namespace MC.Cut.Strip.Zones
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
theorem offStage (r : Fresh F) (m : g ∈ F) (v : join3 g) : val g ∉ stage F := by
  intro t
  obtain ⟨_,_,a,s,_⟩ := stageInfo r
  obtain ⟨b,d⟩ := s g m t
  obtain ⟨f,q⟩ := Bool.and_eq_true_iff.mp v
  have e := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp f).1).2
  have y := bne_iff_ne.mp q
  have j : val g &&& stripe 2 = 0 := Classical.byContradiction fun n => e (confined2 (a _ t) n)
  have l : g.1 &&& stripe 2 = g.2 &&& stripe 2 := by unfold val at j;bv_decide
  have i : g.1 &&& stripe 2 ≠ 0 := by unfold incoming at y;split at y <;> first | assumption | exact l ▸ y
  have h := confined2 (a _ b) i
  have k := confined2 (a _ d) (by rw [← l];exact i)
  rw [val,imageXor,h,k] at e
  exact e (by simp)

theorem together (p : Local F) :
    (F.filter (active3)).length + (F.filter (join3)).length ≤ area3 F + size F 3 := by
  let f := fun g => keep3 F g || privateAt F 3 g
  have active {g} (_m : g ∈ F) (u : insideZone 3 (val g)) (b : val g ∉ stage F) : f g := by
    have e := (boxInfo (stage F) 3 F).2.1
    rw [if_neg (by decide)] at e
    exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨u,by simp [e,b]⟩))
  have y : ∀ g ∈ F, active3 g → f g := by
    intro g m a
    obtain ⟨b,d⟩ := Bool.and_eq_true_iff.mp a
    by_cases j : val g ∈ stage F
    · exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr j,d⟩))
    exact active m (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp b).1).1 j
  have z : ∀ g ∈ F, join3 g → f g := by
    intro g m a
    have b := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).1).1).1
    exact active m b (offStage p.fr m a)
  have dis : ∀ g, active3 g → join3 g → False := by
    intro g a b
    simp only [active3,join3,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at a b
    exact b.1.2.elim a.1.1.2 a.1.2
  suffices ∀ G : List Gate, G ⊆ F →
      (G.filter (active3)).length + (G.filter (join3)).length ≤
      (G.filter (keep3 F)).length + (G.filter (privateAt F 3)).length from this F (List.Subset.refl _)
  intro G
  induction G with
  | nil => simp
  | cons g G ih =>
    intro sub
    obtain ⟨m,u⟩ := List.cons_subset.mp sub
    have d := ih u
    have h := y _ m;have l := z _ m;have e := dis g
    unfold f at h l
    simp only [Bool.or_eq_true] at h l
    rw [List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons]
    generalize active3 g = a at h e ⊢
    generalize join3 g = b at l e ⊢
    generalize keep3 F g = u1 at h l ⊢
    generalize privateAt F 3 g = u2 at h l ⊢
    cases a <;> cases b <;> cases u1 <;> cases u2 <;> simp at h l e ⊢ <;> omega


end MC.Cut.Strip.Zones
