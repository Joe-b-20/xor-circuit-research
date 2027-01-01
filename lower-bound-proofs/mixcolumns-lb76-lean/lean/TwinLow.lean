import TwinShear
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Twinned
variable {X Y : Mask} {g' : Gate} {a b : Nib}
open MC.Side (Reach)
variable {pr : Prop} {H : List MC.Side.Val}

theorem flip (ij : Triple.Pair i j) : Triple.Pair j i :=
  ij.symm.imp And.symm And.symm

theorem read (p : Valid F) (ij : Triple.Pair i j) (b : Bridge.Uniform F i j X)
    (m : x ∈ wires F) (n : x ∉ stage F) (u : uses F i x) (k : x &&& stripe j ≠ 0) :
    x &&& stripe j = X := by
  obtain ⟨s,d,c,w⟩ := u
  have off : Lens.window s &&& stripe j = 0 := by
    have tab : ∀ s ∈ positions, block s = i → Lens.window s &&& stripe j = 0 := by
      rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
    exact tab s d (beq_iff_eq.mp c)
  have e := Bridge.uniformGap p b m n d (beq_iff_eq.mp c) (decide_eq_true (.inl w))
    (by unfold seeAt;bv_decide)
  have v := b.lane
  unfold Flow.rest seeAt at e
  unfold localTo at v;bv_decide

theorem stageRun (p : Valid F) (ij : Triple.Pair i j) (b : x ∈ stage F) :
    Reach (list F i j t a pr ++ H) (look i j t a x) := by
  suffices y : x ∈ stage F → Reach (list F i j t a pr ++ H) (look i j t a x) from y b
  apply ancestors (P:=fun x => x ∈ stage F → Reach (list F i j t a pr ++ H) (look i j t a x))
    p.ok.1 _ _ ((stageInfo p.fr).2.1 b)
  · intro y m _ _
    exact .base (input ij m)
  intro g m l r z
  obtain ⟨u,v⟩ := (stageInfo p.fr).2.2.2.1 _ m z
  exact allow ij m (.inr z) (fun h => (h.2.2.1 z).elim) (l u) (r v)

theorem fixedLow (ij : Triple.Pair i j) (b : localTo i Y) (n : x &&& stripe i = Y) :
    look i j t a Y = (0 : Nib) ++ nib i x := by
  have off : Y &&& stripe j = 0 := by
    have s : stripe i &&& stripe j = 0 := by
      rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    unfold localTo at b;bv_decide
  rw [plain off,face]
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold nib stripe at * <;> bv_decide

theorem lowRun (p : Valid F) (ij : Triple.Pair i j) (b : Bridge.Uniform F j i Y)
    (m : x ∈ wires F) (v : frontier F i j x)
    (c : top j t a x = 0 ∨ look i j t a x ∈ H) :
    Reach (list F i j t a pr ++ H) (look i j t a x) := by
  by_cases n : nib i x = 0
  · exact .base (clear n)
  have nz : x &&& stripe i ≠ 0 := by
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold nib stripe at * <;> bv_decide
  have f := read p (flip ij) b m v.2.2.1 v.2.1 nz
  have k : Reach (list F i j t a pr ++ H) (look i j t a Y) := stageRun p ij b.st
  rw [fixedLow ij b.lane f] at k
  rcases c with z|z
  · rw [look,z]; exact k
  have u : top j t a x ++ (0 : Nib) ∈ MC.Side.base :=
    (show ∀ h : Nib, h ++ (0 : Nib) ∈ MC.Side.base by native_decide) _
  have eq : (0 : Nib) ++ nib i x ^^^ (top j t a x ++ (0 : Nib)) = look i j t a x := by
    rw [BitVec.xor_append];simp [look]
  have h := Reach.step k (.base u) (by rw [eq];exact .inr (List.mem_append.mpr (.inr z)))
  rwa [eq] at h
end Twinned
end
end MC.Cut.Strip.Fold.Triad.TwoGap
