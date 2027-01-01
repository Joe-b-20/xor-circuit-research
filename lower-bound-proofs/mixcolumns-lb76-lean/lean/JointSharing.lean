import JointFourth
namespace MC.Cut.Strip.Joint
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {tag : Gate → Mask} {g : Gate} {x : Mask} {i j : Nat}
def keep3 (F : List Gate) (g : Gate) :=
  (stage F).contains (val g) && val g &&& stripe 3 != 0
def area3 (F : List Gate) := (F.filter (keep3 F)).length

theorem confined2 (a : Pure x) (b : x &&& stripe 2 ≠ 0) : image x = 0 := by
  have z : nib 2 x ≠ 0 := by
    intro h
    exact b (by simpa using extract 2 (by decide) x 0 (h.trans (nib0 2).symm))
  have h : x &&& stripe 2 = x := a 2 (by decide) z
  unfold image stripe at *;bv_decide

theorem outsideMix (r : Fresh F) (m : g ∈ F) (v : mix F tag g) : val g ∉ stage F := by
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

theorem combined3 (p : Forward F (F.map tag)) (c : Quiet F tag 3) :
    (F.filter (work F tag)).length + (F.filter (mix F tag)).length ≤ area3 F + volume F tag 3 := by
  let f := fun g => keep3 F g || live F tag 3 g
  have active {g} (m : g ∈ F) (u : mark F tag 3 (val g)) (b : val g ∉ stage F) : f g := by
    have e := (boxInfo (stage F) 3 F).2.1
    rw [if_neg (by decide)] at e
    exact Bool.or_eq_true_iff.mpr (.inr (markLive p c (by decide) m u (by rw [e];exact b)))
  have y : ∀ g ∈ F, work F tag g → f g := by
    intro g m a
    obtain ⟨b,d⟩ := Bool.and_eq_true_iff.mp a
    by_cases j : val g ∈ stage F
    · exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr j,d⟩))
    exact active m (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp b).1).1 j
  have z : ∀ g ∈ F, mix F tag g → f g := by
    intro g m a
    have b := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).1).1).1
    exact active m b (outsideMix p.fr m a)
  have dis : ∀ g, work F tag g → mix F tag g → False := by
    intro g a b
    simp only [work,mix,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at a b
    exact b.1.2.elim a.1.1.2 a.1.2
  suffices ∀ G : List Gate, G ⊆ F →
      (G.filter (work F tag)).length + (G.filter (mix F tag)).length ≤
      (G.filter (keep3 F)).length + (G.filter (live F tag 3)).length from this F (List.Subset.refl _)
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
    generalize work F tag g = a at h e ⊢
    generalize mix F tag g = b at l e ⊢
    generalize keep3 F g = u1 at h l ⊢
    generalize live F tag 3 g = u2 at h l ⊢
    cases a <;> cases b <;> cases u1 <;> cases u2 <;> simp at h l e ⊢ <;> omega

def spare0 (F : List Gate) (tag : Gate → Mask) :=
  (F.map fun g => if low (val g) = 0 then 0 else spare F tag g).sum
theorem splitSpare (F : List Gate) (tag : Gate → Mask) :
    spare0 F tag + spare3 F tag = unusedGates F tag := by
  unfold spare0 spare3 outside unusedGates
  generalize spare F tag = f
  induction F with
  | nil => simp
  | cons g F ih =>
    simp only [List.map_cons,List.sum_cons]
    split <;> omega
theorem firstBudget (p : Forward F (F.map tag)) (n : ¬Crosses F tag) :
    area (pool F) F ≤ area (stage F) F + volume F tag 0 + spare0 F tag := by
  suffices ∀ G : List Gate, G ⊆ F → area (pool F) G ≤ area (stage F) G +
      (G.filter (live F tag 0)).length + (G.map fun g => if low (val g) = 0 then 0 else spare F tag g).sum from this F (List.Subset.refl _)
  intro G
  induction G with
  | nil => simp [area]
  | cons g G ih =>
    intro q
    obtain ⟨m,u⟩ := List.cons_subset.mp q
    have a := ih u
    unfold area at *
    rw [List.filter_cons,List.filter_cons,List.filter_cons,List.map_cons,List.sum_cons]
    by_cases r : region (pool F) g
    · rw [if_pos r,if_neg (bne_iff_ne.mp (Bool.and_eq_true_iff.mp r).2)]
      by_cases d : val g ∈ stage F
      · have v : region (stage F) g := Bool.and_eq_true_iff.mpr
          ⟨List.contains_iff_mem.mpr d,(Bool.and_eq_true_iff.mp r).2⟩
        rw [if_pos v];split <;> simp only [List.length_cons] <;> omega
      by_cases l : live F tag 0 g
      · rw [if_pos l];split <;> simp only [List.length_cons] <;> omega
      have z : sites F tag g = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro i h
        have y := uniqueSite p n m r h
        subst i;exact l (List.mem_filter.mp h).2
      have y : spare F tag g = 1 := by simp [spare,load,retained,d,z]
      rw [y,if_neg l];split <;> simp only [List.length_cons] <;> omega
    rw [if_neg r];split <;> split <;> simp only [List.length_cons] <;> omega

end MC.Cut.Strip.Joint
