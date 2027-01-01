import SideOpening
namespace MC.Cut.Strip.Fold.Triad.Triple
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable {F : List Gate} {x : Mask} {g : Gate}

private theorem beforeShape (n : ¬act x) : view2 x ∈ raw := by
  have z : x &&& (stripe 0 ||| stripe 3) = 0 := by simpa [act] using n
  have b : nib 0 x = 0 ∧ nib 3 x = 0 := by unfold stripe nib at *; bv_decide
  rw [view2,face,face,b.1,b.2]
  exact (show ∀ i : Nib, (i ++ (0:Nib),i ++ (0:Nib)) ∈ raw by native_decide) _

def shapePattern (v w : BitVec 8 × BitVec 8) :=
  let a := v.1 ^^^ w.1
  let b := v.2 ^^^ w.2
  (!MC.Side.targets.contains a && !MC.Side.targets.contains b) &&
    (decide ((a.extractLsb' 0 4) = 0 ∨ (b.extractLsb' 0 4) = 0 ∨
      (a.extractLsb' 0 4 ∈ [1,2,4,8] ∧ b.extractLsb' 0 4 ∈ [1,2,4,8])))

private theorem shapeInitial : raw.all (fun v => raw.all (shapePattern v)) = true := by native_decide

private theorem shapeGate (l : view2 g.1 ∈ raw) (r : view2 g.2 ∈ raw) :
    ¬terminal g ∧ (nib 0 (val g) = 0 ∨ nib 3 (val g) = 0 ∨
      (nib 0 (val g) ∈ [1,2,4,8] ∧ nib 3 (val g) ∈ [1,2,4,8])) := by
  have k := List.all_eq_true.mp (List.all_eq_true.mp shapeInitial _ l) _ r
  simp only [shapePattern,view2,←faceVal,Bool.and_eq_true,
    Bool.not_eq_true'] at k
  obtain ⟨⟨a,b⟩,u⟩ := k
  constructor
  · unfold terminal;rw [a,b];simp
  have low (i : Nat) : (face i (val g)).extractLsb' 0 4 = nib i (val g) := by
    unfold face; bv_decide
  simpa only [low,decide_eq_true_eq] using u

theorem firstShape (p : Valid F) :
    ∃ g ∈ F, live g ∧ ¬terminal g ∧ (nib 0 (val g) = 0 ∨ nib 3 (val g) = 0 ∨
      (nib 0 (val g) ∈ [1,2,4,8] ∧ nib 3 (val g) ∈ [1,2,4,8])) := by
  apply Classical.byContradiction;intro no
  have prior : ∀ x ∈ wires F, view2 x ∈ raw := by
    intro x m
    apply ancestors (P := fun y => view2 y ∈ raw) p.ok.1 _ _ m
    · intro y a _
      exact List.mem_append.mpr (.inl (List.mem_map_of_mem a))
    intro g h l r
    by_cases u : act (val g)
    · by_cases a : quiet g.1
      · rw [view2,faceVal,faceVal,faceQuiet (Or.inl rfl) a,faceQuiet (Or.inr rfl) a]
        simpa [view2] using r
      by_cases b : quiet g.2
      · rw [view2,faceVal,faceVal,faceQuiet (Or.inl rfl) b,faceQuiet (Or.inr rfl) b]
        simpa [view2] using l
      exact False.elim (no ⟨g,h,by simp [live,feed,u,a,b],shapeGate l r⟩)
    exact beforeShape u
  have m := prior (row 0) (p.ok.2 (row 0) (by native_decide))
  exact (by native_decide : view2 (row 0) ∉ raw) m

end MC.Cut.Strip.Fold.Triad.Triple
