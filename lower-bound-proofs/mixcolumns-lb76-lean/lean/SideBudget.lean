import FreeReach
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Routes Triple
set_option maxHeartbeats 2000000
variable {F : List Gate} {i j : Nat}

/-- The active gates producing a target on side i with the other side blank. -/
def sideTerminal (i j : Nat) (g : Gate) :=
  Triple.live g && nib j (val g) == 0 && MC.Side.targets.contains (face i (val g))

/-- Each of the eight different target signatures at side i has a live
producer whose j projection is zero. -/
theorem sideTerminalCover (p : Valid F) (s : Triple.Pair i j) :
    MC.Side.targets ⊆ (F.filter (sideTerminal i j)).map (fun g => face i (val g)) := by
  have joint : ∀ t ∈ MC.Side.targets, t ∉ MC.Side.base ∧
      (t,(0 : Nib)) ∈ outputs.map (fun x => (face i x,nib j x)) := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  intro t m
  obtain ⟨nz,h⟩ := joint _ m
  obtain ⟨x,mx,ex⟩ := List.mem_map.mp h
  obtain ⟨u,v⟩ := Prod.mk.inj ex
  obtain ⟨g,mg,l,a,b⟩ := (liveSource p s (p.ok.2 x mx)).resolve_left
    (fun z => nz (u ▸ z))
  have e := a.trans u
  have r := b.trans v
  exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨mg,by simp [sideTerminal,l,e,r,m]⟩,e⟩

theorem sideTerminalEight (p : Valid F) (s : Triple.Pair i j) :
    8 ≤ (F.filter (sideTerminal i j)).length := by
  have t := subLen (show MC.Side.targets.Nodup by decide) (sideTerminalCover p s)
  rw [List.length_map] at t
  exact t

private theorem sideDisjoint (F : List Gate) (i j : Nat) :
    (F.filter (fun g => Triple.live g && nib j (val g) != 0)).length +
    (F.filter (pureHelper i j)).length + (F.filter (sideTerminal i j)).length ≤
    (F.filter Triple.live).length := by
  induction F with
  | nil => exact Nat.le_refl _
  | cons g F ih =>
    have a : pureHelper i j g → Triple.live g ∧ nib j (val g) = 0 ∧
        face i (val g) ∉ MC.Side.targets := by
      simp [pureHelper,Triple.aux]
      grind
    have b : sideTerminal i j g → Triple.live g ∧ nib j (val g) = 0 ∧
        face i (val g) ∈ MC.Side.targets := by simp [sideTerminal];grind
    have c : (Triple.live g && nib j (val g) != 0) → Triple.live g ∧ nib j (val g) ≠ 0 := by simp
    rw [List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons]
    grind only [List.length_cons]

theorem sideCost (p : Valid F) (s : Triple.Pair i j) :
    (F.filter (fun g => Triple.live g && nib j (val g) != 0)).length +
      (P F i j).length + 8 ≤ (F.filter Triple.live).length := by
  have := sideTerminalEight p s
  have := sideDisjoint F i j
  rw [P,List.length_map]
  omega

theorem sideBudget (p : Valid F) (s : Triple.Pair i j) (n : (F.filter Triple.live).length ≤ 26) :
    (F.filter (fun g => Triple.live g && nib j (val g) != 0)).length +
      (P F i j).length ≤ 18 := by
  have := sideCost p s
  omega

end MC.Cut.Strip.Fold.Triad.TwoGap
