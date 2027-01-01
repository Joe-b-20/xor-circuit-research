import SixClaim
import Fast036
namespace MC.Cut.Strip.Fold.Triad.Six
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Joint Routes Lens Flow Trail Portals Harbor Physical Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {x y : Mask} {g : Gate} {i : Nat}

def finalSix (g : Gate) := (primary (col 6)).contains (val g)
theorem hasGate (p : Valid F) (m : x ∈ primary (col 6)) : ∃ g ∈ F, val g = x := by
  have a := p.ok.2 x (RankEdit.over 6 (by decide) m)
  have z : x ∉ inputs := by
    have b : (primary (col 6)).all (fun x => !inputs.contains x) := by native_decide
    simpa using List.all_eq_true.mp b _ m
  exact List.mem_map.mp ((List.mem_append.mp a).resolve_right z)
theorem finalCount (p : Valid F) : 4 ≤ (F.filter finalSix).length := by
  have nd : (primary (col 6)).Nodup := by native_decide
  have s : primary (col 6) ⊆ (F.filter finalSix).map val := by
    intro x m
    obtain ⟨g,u,rfl⟩ := hasGate p m
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨u,List.contains_iff_mem.mpr m⟩)
  have := subLen nd s
  rw [List.length_map] at this;exact this

theorem quota (p : Valid F) :
    34 + ((F.filter (fun g => feed g || stray g)).length - 11) ≤
      (F.filter (claim F)).length + Joint.paid F 0 + Joint.paid F 3 := by
  have u := account p F
  have := Triple.sevenHelpers p
  have := Triple.sixteen p
  have := Triple.extraCost F
  have := eleven p
  unfold Joint.paid;omega

theorem separateSix (p : Valid F) (c : Clean F [2,5,7]) (K : Gate → Bool)
    (outside : ∀ g ∈ F, K g → ¬Taken F [2,5,7] g ∧ ¬claim F g) :
    kept F + Routes.size F 2 + Routes.size F 5 + Routes.size F 7 +
      (F.filter (claim F)).length + (F.filter K).length ≤ F.length := by
  have h := Physical.separate p (show [2,5,7] ⊆ positions by decide) (by decide) c
    (fun g => claim F g || K g) (fun g m t =>
      (Bool.or_eq_true_iff.mp t).elim (exclude p c m) (fun b => (outside _ m b).1))
  have eq : ∀ G : List Gate, G ⊆ F → (G.filter (claim F)).length + (G.filter K).length ≤
      (G.filter (fun g => claim F g || K g)).length := by
    intro G
    induction G with
    | nil => simp
    | cons g G ih =>
      intro s
      obtain ⟨a,t⟩ := List.cons_subset.mp s
      have j := ih t
      have y : K g → claim F g → False := fun v => (outside g a v).2
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      cases w : K g <;> cases u : claim F g <;> simp [w,u] at y ⊢ <;> omega
  have := eq F (List.Subset.refl _)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
  omega

theorem finalOutside (p : Valid F) (c : Clean F [2,5,7]) (m : g ∈ F) (u : finalSix g) :
    ¬Taken F [2,5,7] g ∧ ¬claim F g := by
  have z := List.contains_iff_mem.mp (show (primary (col 6)).contains (val g) from u)
  refine ⟨noOther p (by decide) c m (j:=6) (by decide) (by decide) z,?_⟩
  have f : (primary (col 6)).all (fun x => !act x && high x == 0) := by native_decide
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp f _ z)
  simp [claim,stray,(by simpa using a : act (val g) = false),beq_iff_eq.mp b]

structure Tight (F : List Gate) : Prop where
  clean : Clean F [2,5,7]
  full : ∀ g ∈ F, Taken F [2,5,7] g ∨ claim F g ∨ finalSix g
  none : ∀ x ∈ wires F, quiet x ≠ true → x &&& stripe 5 = 0
  cap : (F.filter finalSix).length ≤ 4

theorem locked (p : Valid F) (c : Clean F [2,5,7]) (l : F.length ≤ 76)
    (price : 38 + Joint.paid F 0 + Joint.paid F 3 ≤
      kept F + Routes.size F 2 + Routes.size F 5 + Routes.size F 7) : Tight F := by
  have a := quota p
  have b := finalCount p
  have d := separateSix p c finalSix (fun _ => finalOutside p c)
  refine ⟨c,?_,fun _ m q => avoidsFive p (by omega) m q,by omega⟩
  let K := fun g => decide (¬Taken F [2,5,7] g ∧ ¬claim F g)
  have e := separateSix p c K (fun _ _ w => of_decide_eq_true w)
  have z : F.filter finalSix = F.filter K := by

    have i : (F.filter finalSix).filter K = F.filter finalSix := by
      apply List.filter_eq_self.mpr
      intro g m
      obtain ⟨v,w⟩ := List.mem_filter.mp m
      exact decide_eq_true (finalOutside p c v w)
    have sl : (F.filter finalSix).Sublist (F.filter K) := by
      rw [←i];exact List.Sublist.filter _ List.filter_sublist
    have := sl.length_le
    exact sl.eq_of_length (by omega)
  intro g m
  apply Classical.byContradiction;intro no
  have v : g ∈ F.filter K := List.mem_filter.mpr ⟨m,
    decide_eq_true ⟨fun a => no (.inl a),fun b => no (.inr (.inl b))⟩⟩
  rw [←z] at v
  exact no (.inr (.inr (List.mem_filter.mp v).2))

end
end MC.Cut.Strip.Fold.Triad.Six
