import QuietPair96

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
variable {F : List Gate} {g : Gate} {x y : Mask}

def Light6 (x : Mask) : Prop :=
  (image true x &&& 15 = 0 ∨ image true x &&& 15 = 7 ∨ image true x &&& 15 = 11 ∨
    image true x &&& 15 = 13 ∨ image true x &&& 15 = 14) ∧
  ((image true x ^^^ (image true x >>> 1) ^^^ (image true x >>> 2) ^^^
    (image true x >>> 3)) &&& 16) = 0

private theorem tag5 (m : x ∈ rows false) : Exterior.tag x ≠ 0 :=
  bne_iff_ne.mp (List.all_eq_true.mp
    (show (rows false).all (fun y => Exterior.tag y != 0) by native_decide) _ m)

private theorem tagZero46 (p : Valid F) (r : Exterior.visible F ≤ 46)
    (m : x ∈ Exterior.boundary F) : x = 0 := by
  apply Classical.byContradiction
  intro nz
  have sub : [x,0] ⊆ Exterior.boundary F := List.cons_subset.mpr
    ⟨m,List.cons_subset.mpr ⟨Exterior.zero F,List.nil_subset _⟩⟩
  have t := Exterior.capacity p.ok sub (by simp;exact nz)
  have := Exterior.overVisible32 p.ok
  rw [show (F.filter Seventh.incoming).length - 14 = 0 by omega] at t
  contradiction

theorem regular5 (p : Valid F) (r : Exterior.visible F ≤ 46) :
    ∀ g ∈ F, val g ∈ rows false → Triple.quiet g.1 ∧ Triple.quiet g.2 := by
  intro g m u
  exact ⟨Classical.byContradiction (fun ne => tag5 u (tagZero46 p r (Exterior.touch p.ok m (.inl ne)))),
    Classical.byContradiction (fun ne => tag5 u (tagZero46 p r (Exterior.touch p.ok m (.inr ne))))⟩

private theorem tagTwo47 (p : Valid F) (r : Exterior.visible F ≤ 47)
    (m : x ∈ Exterior.boundary F) (n : y ∈ Exterior.boundary F) (u : y ≠ 0) :
    x = 0 ∨ x = y := by
  by_cases a : x = 0
  · exact .inl a
  right
  apply Classical.byContradiction
  intro d
  have sub : [x,y,0] ⊆ Exterior.boundary F := List.cons_subset.mpr
    ⟨m,List.cons_subset.mpr ⟨n,List.cons_subset.mpr ⟨Exterior.zero F,List.nil_subset _⟩⟩⟩
  have t := Exterior.capacity p.ok sub (by simp [d];exact ⟨a,u⟩)
  have := Exterior.overVisible32 p.ok
  have le : (F.filter Seventh.incoming).length - 14 ≤ 1 := by omega
  have w := Nat.pow_le_pow_right (by decide : 0 < 2) le
  exact (show ¬3 ≤ 2^1 by decide) (Nat.le_trans t w)

private theorem ofTag (h : Exterior.tag x = 0 ∨ Exterior.tag x ∈ (rows false).map Exterior.tag) :
    Light6 x := by
  rw [show (rows false).map Exterior.tag =
    ([0x20202000,0x20200020,0x20002020,0x00202020] : Word) by native_decide] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Exterior.tag,stripe] at h
  have eq : image true x = nib 6 x ++ nib 5 x := rfl
  simp only [Light6,eq,nib]
  clear eq
  unfold Mask at *
  bv_decide

theorem lightSix (p : Valid F)
    (r : Exterior.visible F ≤ 46 ∨ (Exterior.visible F ≤ 47 ∧
      ∃ g ∈ F, val g ∈ rows false ∧ (Triple.quiet g.1 ≠ true ∨ Triple.quiet g.2 ≠ true)))
    (u : g ∈ F) (v : Triple.quiet g.1 ≠ true ∨ Triple.quiet g.2 ≠ true) : Light6 (val g) := by
  have t := Exterior.touch p.ok u v
  apply ofTag
  rcases r with l|⟨l,h,m,o,q⟩
  · exact .inl (tagZero46 p l t)
  exact (tagTwo47 p l t (Exterior.touch p.ok m q) (tag5 o)).imp_right
    (fun e => List.mem_map.mpr ⟨_,o,e.symm⟩)
end MC.Cut.Strip.Fold.Triad.QuietRoutes
