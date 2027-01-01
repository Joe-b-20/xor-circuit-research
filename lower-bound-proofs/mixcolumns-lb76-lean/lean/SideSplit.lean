import SideOpening

namespace MC.Cut.Strip.Fold.Triad.Triple
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

variable {F : List Gate} {x : Mask} {i j : Nat} {t : MC.Side.Val}

theorem quietView (ij : (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)) :
    quiet x = true ↔ (face i x, nib j x) = (0,0) := by
  rw [Prod.mk.injEq]
  simp only [quiet,act,high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq]
  unfold face nib stripe
  rcases ij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> bv_decide

/-- In the joint projection a wire outside the free face values has a
live producer with the same value on all three stripes. -/
theorem rawOrLive (p : Valid F) (ij : (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)) (m : x ∈ wires F) :
    (face i x ∈ MC.Side.base ∧ (nib j x = 0 ∨ nib i x = 0)) ∨
    ∃ g ∈ F, live g ∧ face i (val g) = face i x ∧ nib j (val g) = nib j x := by
  have s : i = 0 ∨ i = 3 := ij.imp And.left And.left
  apply ancestors (P := fun y => (face i y ∈ MC.Side.base ∧ (nib j y = 0 ∨ nib i y = 0)) ∨
    ∃ g ∈ F, live g ∧ face i (val g) = face i y ∧ nib j (val g) = nib j y) p.ok.1 _ _ m
  · intro y my _
    have dis : inputs.all (fun v => decide (nib j v = 0 ∨ nib i v = 0)) := by
      rcases ij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> native_decide
    exact .inl ⟨faceInputs s (List.mem_map.mpr ⟨y,my,rfl⟩),
      of_decide_eq_true (List.all_eq_true.mp dis y my)⟩
  intro g mg a b
  by_cases f : act (val g)
  case neg =>
    have z : nib i (val g) = 0 := by
      have h : val g &&& (stripe 0 ||| stripe 3) = 0 := by simpa [act] using f
      generalize val g = v at *
      unfold nib stripe at *
      rcases s with rfl|rfl <;> bv_decide
    have u : face i (val g) ∈ MC.Side.base := Classical.byContradiction (fun m => f (faceActive s m))
    exact .inl ⟨u,.inr z⟩
  have vi : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
  have zero (x : Mask) (m : face i x = 0) : nib i x = 0 := by
    unfold face at m
    bv_decide
  have w : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
  by_cases q : quiet g.1
  · obtain ⟨l,r⟩ := Prod.mk.inj ((quietView ij).mp q)
    rw [faceVal,w,vi,l,r,zero _ l]
    simpa using b
  by_cases u : quiet g.2
  · obtain ⟨l,r⟩ := Prod.mk.inj ((quietView ij).mp u)
    rw [faceVal,w,vi,l,r,zero _ l]
    simpa using a
  exact .inr ⟨g,mg,by simp [live,feed,f,q,u],rfl,rfl⟩

/-- In the joint projection a wire outside the free face values has a
live producer with the same value on all three stripes. -/
theorem liveSource (p : Valid F) (ij : (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)) (m : x ∈ wires F) :
    face i x ∈ MC.Side.base ∨
    ∃ g ∈ F, live g ∧ face i (val g) = face i x ∧ nib j (val g) = nib j x := by
  exact (rawOrLive p ij m).imp_left And.left

private theorem targetsJoint (ij : (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)) :
    ∀ t ∈ MC.Side.targets, t ∉ MC.Side.base ∧
      (t,(0 : Nib)) ∈ outputs.map (fun x => (face i x,nib j x)) := by
  rcases ij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> native_decide

theorem splitTarget (p : Valid F) (ij : (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0))
    (m : t ∈ MC.Side.targets) :
    ∃ a b : Mask, a ∈ wires F ∧ b ∈ wires F ∧ face i a ^^^ face i b = t ∧
      nib j a = nib j b ∧ (face i a,nib j a) ≠ (0,0) ∧ (face i b,nib j b) ≠ (0,0) := by
  obtain ⟨nz,h⟩ := targetsJoint ij t m
  obtain ⟨x,mx,ex⟩ := List.mem_map.mp h
  obtain ⟨u,v⟩ := Prod.mk.inj ex
  obtain ⟨g,mg,l,a,b⟩ := (liveSource p ij (p.ok.2 x mx)).resolve_left
    (fun z => nz (u ▸ z))
  have e := a.trans u
  have r := b.trans v
  rw [faceVal] at e
  rw [show nib j (val g) = nib j g.1 ^^^ nib j g.2 from nibXor _ _ _] at r
  have k : ¬quiet g.1 ∧ ¬quiet g.2 := by
    simp [live,feed] at l
    grind
  have w := allWires p.ok.1 mg
  exact ⟨g.1,g.2,w (by simp [eqn]),w (by simp [eqn]),e,by bv_decide,
    fun z => k.1 ((quietView ij).mpr z),fun z => k.2 ((quietView ij).mpr z)⟩


private def pool (h : MC.Side.Val) := MC.Side.base ++ MC.Side.targets ++ [h]

private theorem singleTable : ∀ h : MC.Side.Val,
    (MC.Side.targets.all fun t => (pool h).any fun a => (pool h).any fun b =>
      decide (a ^^^ b = t ∧ a ≠ 0 ∧ b ≠ 0)) = false := by native_decide

theorem noSingleton (h : MC.Side.Val)
    (s : ∀ t ∈ MC.Side.targets, ∃ a ∈ MC.Side.base ++ MC.Side.targets ++ [h],
      ∃ b ∈ MC.Side.base ++ MC.Side.targets ++ [h], a ^^^ b = t ∧ a ≠ 0 ∧ b ≠ 0) : False := by
  have k := singleTable h
  rw [← Bool.not_eq_true] at k
  apply k
  apply List.all_eq_true.mpr
  intro t mt
  obtain ⟨a,ma,b,mb,u⟩ := s t mt
  exact List.any_eq_true.mpr ⟨a,ma,List.any_eq_true.mpr ⟨b,mb,decide_eq_true u⟩⟩

end MC.Cut.Strip.Fold.Triad.Triple
