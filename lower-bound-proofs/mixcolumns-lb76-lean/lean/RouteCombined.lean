import RouteImage
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 4400000
set_option maxRecDepth 11000
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
noncomputable section
open Classical
theorem offStage (r : Fresh F) (m : g ∈ F) (v : (join3 F) g) : val g ∉ stage F := by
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

theorem together (p : Valid F) (G : List Gate) (sub : G ⊆ F) :
    (G.filter (active3 F)).length + (G.filter (join3 F)).length ≤
      (G.filter (keep3 F)).length + (G.filter (privateAt F 3)).length := by
  let f := fun g => keep3 F g || privateAt F 3 g
  have active {g} (_m : g ∈ F) (u : usedAt F 3 (val g)) (b : val g ∉ stage F) : f g := by
    have e := (boxInfo (stage F) 3 F).2.1
    rw [if_neg (by decide)] at e
    exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨u,by simp [e,b]⟩))
  have y : ∀ g ∈ F, (active3 F) g → f g := by
    intro g m a
    obtain ⟨b,d⟩ := Bool.and_eq_true_iff.mp a
    by_cases j : val g ∈ stage F
    · exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr j,d⟩))
    exact active m (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp b).1).1 j
  have z : ∀ g ∈ F, (join3 F) g → f g := by
    intro g m a
    have b := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).1).1).1
    exact active m b (offStage p.fr m a)
  have dis : ∀ g, (active3 F) g → (join3 F) g → False := by
    intro g a b
    simp only [active3,join3,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at a b
    exact b.1.2.elim a.1.1.2 a.1.2
  induction G with
  | nil => simp
  | cons g G ih =>
    obtain ⟨m,u⟩ := List.cons_subset.mp sub
    have d := ih u
    have h := y _ m;have l := z _ m;have e := dis g
    unfold f at h l
    simp only [Bool.or_eq_true] at h l
    rw [List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons]
    generalize (active3 F) g = a at h e ⊢
    generalize (join3 F) g = b at l e ⊢
    generalize keep3 F g = u1 at h l ⊢
    generalize privateAt F 3 g = u2 at h l ⊢
    cases a <;> cases b <;> cases u1 <;> cases u2 <;> simp at h l e ⊢ <;> omega


theorem allCounted (p : Valid F) (t : (F.filter (active3 F)).length +
    (F.filter (join3 F)).length = area3 F + size F 3)
    (m : x ∈ wires F) (a : usedAt F 3 x) (e : image x = 0) : x ∈ stage F := by
  rcases List.mem_append.mp m with m|m
  · obtain ⟨g,h,rfl⟩ := List.mem_map.mp m
    by_cases l : val g ∈ stage F
    · exact l
    have u : privateAt F 3 g := by
      have q := (boxInfo (stage F) 3 F).2.1
      rw [if_neg (by decide)] at q
      simp [privateAt,q,l,a]
    have b : ¬active3 F g := by
      have d : val g &&& stripe 3 = 0 := Classical.byContradiction fun n =>
        (imageLow _).2 n (by simp [e,Joint.low])
      simp [active3,d]
    have v : ¬join3 F g := by simp [join3,e]
    let s := F.erase g
    have perm : F.Perm (g::s) := List.perm_cons_erase h
    have z := together p s (fun _ m => perm.mem_iff.mpr (List.mem_cons_of_mem _ m))
    have eq (f : Gate → Bool) : (F.filter f).length = ((g::s).filter f).length :=
      (perm.filter _).length_eq
    unfold area3 size at t
    rw [eq,eq (join3 F),eq (keep3 F),eq (privateAt F 3),List.filter_cons,if_neg b,
      List.filter_cons,if_neg v,List.filter_cons,List.filter_cons,if_pos u,List.length_cons] at t
    split at t <;> try rw [List.length_cons] at t
    all_goals omega
  exact (stageInfo p.fr).1 m

end
end MC.Cut.Strip.Routes
