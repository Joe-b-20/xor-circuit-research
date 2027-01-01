import DoubleLow
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
def picked (F : List Gate) (i : Nat) (g : Gate) :=
  aux i g && decide (Core.reaches F (Core.singleBlock i) (val g))

theorem pickedFive (p : Valid F) (s : i = 0 ∨ i = 3) : 5 ≤ (F.filter (picked F i)).length := by
  let H := (F.filter (picked F i)).map (fun g => face i (val g))
  have need : MC.Side.targets ⊆ (primary (col i) ++ primary (col (i+1))).map (face i) := by
    rcases s with rfl|rfl <;> native_decide
  have here (x : Mask) (m : x ∈ wires F) :
      Core.reaches F (Core.singleBlock i) x → MC.Side.Reach H (face i x) := by
    apply ancestors (P:=fun x => Core.reaches F (Core.singleBlock i) x →
      MC.Side.Reach H (face i x)) p.ok.1 _ _ m
    · intro y u _ _
      exact .base (faceInputs s (List.mem_map.mpr ⟨y,u,rfl⟩))
    intro g mg l r t
    obtain ⟨a,b⟩ := Core.follow mg t
    have left := l a
    have right := r b
    by_cases b : face i (val g) ∈ MC.Side.base
    · exact .base b
    by_cases a : Triple.quiet g.1
    · rw [faceVal,faceQuiet s a];simpa using right
    by_cases c : Triple.quiet g.2
    · rw [faceVal,faceQuiet s c];simpa using left
    rw [faceVal]
    apply MC.Side.Reach.step left right
    rw [←faceVal]
    by_cases d : face i (val g) ∈ MC.Side.targets
    · exact .inl d
    right
    have live_g : Triple.live g := by simp [Triple.live,feed,a,c,faceActive s b]
    have m : picked F i g := by simp [picked,aux,live_g,b,d,t]
    exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨mg,m⟩,rfl⟩
  have all (t) (m : t ∈ MC.Side.targets) : MC.Side.Reach H t := by
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp (need m)
    rcases List.mem_append.mp u with a|a
    · have e : i ∈ positions := by rcases s with rfl|rfl <;> decide
      exact here x (p.ok.2 _ (RankEdit.over i e a)) ⟨i,e,by rcases s with rfl|rfl <;> decide,x,a,.here⟩
    have e : i+1 ∈ positions := by rcases s with rfl|rfl <;> decide
    exact here x (p.ok.2 _ (RankEdit.over _ e a)) ⟨i+1,e,by rcases s with rfl|rfl <;> decide,x,a,.here⟩
  have := MC.Side.lower H all
  rwa [show H.length = (F.filter (picked F i)).length from List.length_map _] at this

theorem pickedFacts (s : i = 0 ∨ i = 3) (t : picked F i g) :
    Triple.helper g ∧ val g &&& stripe i ≠ 0 ∧ Core.reaches F (Core.singleBlock i) (val g) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp t
  have r : ¬terminal g := fun y => Triple.disjoint _ s y a
  obtain ⟨d,z⟩ := Bool.and_eq_true_iff.mp a
  refine ⟨by simp [Triple.helper,r,d],?_,of_decide_eq_true b⟩
  have w : nib i (val g) ≠ 0 := by
    intro e
    have y : face i (val g) ∈ MC.Side.base := by
      rw [face,e];exact (show ∀ w : Nib, w ++ (0 : Nib) ∈ MC.Side.base by native_decide) _
    simp [y] at z
  rcases s with rfl|rfl <;> unfold nib stripe at * <;> bv_decide

theorem mutualBoth (p : Valid F) (h : (F.filter Triple.helper).length ≤ 9) :
    ∃ g ∈ F, picked F 0 g ∧ picked F 3 g := by
  apply Classical.byContradiction;intro no
  have a := pickedFive p (.inl rfl)
  have b := pickedFive p (.inr rfl)
  have sub (G : List Gate) (s : G ⊆ F) :
      (G.filter (picked F 0)).length + (G.filter (picked F 3)).length ≤
      (G.filter Triple.helper).length := by
    induction G with
    | nil => simp
    | cons g G ih =>
      obtain ⟨m,t⟩ := List.cons_subset.mp s
      have k := ih t
      have d : picked F 0 g → ¬picked F 3 g := fun u v => no ⟨g,m,u,v⟩
      have v : picked F 0 g → Triple.helper g := fun u => (pickedFacts (.inl rfl) u).1
      have w : picked F 3 g → Triple.helper g := fun u => (pickedFacts (.inr rfl) u).1
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  have := sub F (List.Subset.refl _)
  omega
end
end MC.Cut.Strip.Fold.Triad.TwoGap
