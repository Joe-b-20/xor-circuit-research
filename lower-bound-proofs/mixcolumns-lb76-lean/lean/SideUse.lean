import SideDef
namespace MC.Cut.Strip.Fold.Triad.Triple
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
variable {F : List Gate} {x : Mask} {g : Gate} {i : Nat}

theorem faceVal (i : Nat) (g : Gate) :
    face i (val g) = face i g.1 ^^^ face i g.2 := by
  unfold face val
  rw [nibXor,nibXor,BitVec.xor_append]

theorem faceQuiet (s : i = 0 ∨ i = 3) (h : quiet x) : face i x = 0 := by
  simp only [quiet,act,high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at h
  unfold face nib stripe at *
  rcases s with rfl|rfl <;> bv_decide

theorem faceActive (s : i = 0 ∨ i = 3) (h : face i x ∉ MC.Side.base) : act x := by
  have n : nib i x ≠ 0 := by
    intro e;apply h
    rw [face,e]
    exact (show ∀ y : Nib, y ++ (0 : Nib) ∈ MC.Side.base by native_decide) _
  apply bne_iff_ne.mpr
  unfold nib stripe at *
  rcases s with rfl|rfl <;> bv_decide

theorem faceTargets (s : i = 0 ∨ i = 3) :
    MC.Side.targets ⊆ outputs.map (face i) := by
  rcases s with rfl|rfl <;> native_decide

theorem faceInputs (s : i = 0 ∨ i = 3) :
    inputs.map (face i) ⊆ MC.Side.base := by
  rcases s with rfl|rfl <;> native_decide

def selected (i : Nat) (F : List Gate) :=
  (F.filter (aux i)).map fun g => face i (val g)

theorem reachable (p : Routes.Valid F) (s : i = 0 ∨ i = 3) :
    ∀ t ∈ MC.Side.targets, MC.Side.Reach (selected i F) t := by
  intro t m
  obtain ⟨x,k,rfl⟩ := List.mem_map.mp (faceTargets s m)
  apply ancestors (P:=fun y => MC.Side.Reach (selected i F) (face i y)) p.ok.1 _ _ (p.ok.2 _ k)
  · intro y u _
    exact .base (faceInputs s (List.mem_map.mpr ⟨y,u,rfl⟩))
  intro g mg left right
  by_cases b : face i (val g) ∈ MC.Side.base
  · exact .base b
  by_cases a : quiet g.1
  · rw [faceVal,faceQuiet s a];simpa using right
  by_cases c : quiet g.2
  · rw [faceVal,faceQuiet s c];simpa using left
  rw [faceVal]
  apply MC.Side.Reach.step left right
  rw [←faceVal]
  by_cases d : face i (val g) ∈ MC.Side.targets
  · exact .inl d
  right
  have live_g : live g := by simp [live,feed,a,c,faceActive s b]
  have m : aux i g := by simp [aux,live_g,b,d]
  exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨mg,m⟩,rfl⟩

theorem five (p : Routes.Valid F) (s : i = 0 ∨ i = 3)
    (lower : ∀ H, (∀ t ∈ MC.Side.targets, MC.Side.Reach H t) → 5 ≤ H.length) :
    5 ≤ (F.filter (aux i)).length := by
  have h := lower (selected i F) (reachable p s)
  rwa [selected,List.length_map] at h

end MC.Cut.Strip.Fold.Triad.Triple
