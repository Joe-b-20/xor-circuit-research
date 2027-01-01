import PlaneLogic
import Paint
namespace MC.Plane
open MC.Paint MC.Short
set_option maxHeartbeats 2000000

def layer (c : Mask → Nat) (j : Nat) : Four :=
  ⟨c (bitAt 0 j),c (bitAt 1 j),c (bitAt 2 j),c (bitAt 3 j)⟩
def prev (j : Nat) := (j+7)%8
def pattern (j : Nat) := bitAt 0 j ^^^ bitAt 1 j ^^^ bitAt 2 j ^^^ bitAt 3 j
def doubled (i j : Nat) :=
  bitAt i (prev j) ^^^ (if tapped j then bitAt i 7 else 0)
def actual (i k j : Nat) :=
  pattern j ^^^ bitAt i j ^^^ doubled i j ^^^ doubled k j

/-- A direct check against the original thirty-two coefficient masks. -/
theorem equations : ∀ j ∈ List.range 8,
    (∀ i ∈ List.range 4, bitAt i j ∈ inputs) ∧
    actual 0 1 j ∈ outputs ∧ actual 1 2 j ∈ outputs ∧
    actual 2 3 j ∈ outputs ∧ actual 3 0 j ∈ outputs := by native_decide

theorem one (v : Nat) : atom (tag v) = true := by
  have h : ∀ j ∈ List.range 16, atom (1 <<< j) = true := by decide +kernel
  exact h (v%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))

theorem legal {gs : List Gate} {c : Mask → Nat} (hc : Computes gs)
    (paint : Paints gs c) (j : Nat) (hj : j < 8) :
    Legal (layer c 7) (layer c (prev j)) (layer c j) (tapped j) := by
  intro f
  obtain ⟨A,l,h⟩ := paint (tag ∘ f)
  have az : A 0 = 0 := by have t := l 0 0;simpa using t
  have marked (x : Mask) (m : x ∈ inputs) : A x = tag (f (c x)) := by
    have i : x ∈ wires gs := List.mem_append.mpr (Or.inr m)
    simpa only [boundary_odd false x (by simp [Sharing.core,m]),if_true,
      Function.comp_apply] using h x i
  have out (x : Mask) (m : x ∈ outputs) : atom (A x) = true := by
    rw [h x (hc.2 x m),boundary_odd false x (by simp [Sharing.core,m])]
    exact one _
  have vis (i b : Nat) (hi : i < 4) (hb : b < 8) :
      A (bitAt i b) = tag (f (c (bitAt i b))) :=
    marked _ ((equations b (List.mem_range.mpr hb)).1 i (List.mem_range.mpr hi))
  have dub (i : Nat) (hi : i < 4) :
      A (doubled i j) = tag (f (c (bitAt i (prev j)))) ^^^
        (if tapped j then tag (f (c (bitAt i 7))) else 0) := by
    rw [doubled,l,vis i (prev j) hi (Nat.mod_lt (j+7) (by decide))]
    split
    · rw [vis i 7 hi (by decide)]
    · rw [az]
  obtain ⟨_,a,b,g,d⟩ := equations j (List.mem_range.mpr hj)
  have q := And.intro (And.intro (And.intro (out _ a) (out _ b)) (out _ g)) (out _ d)
  simp only [actual,pattern,l _ _,dub 0 (by decide),dub 1 (by decide),
    dub 2 (by decide),dub 3 (by decide),vis 0 j (by decide) hj,vis 1 j (by decide) hj,
    vis 2 j (by decide) hj,vis 3 j (by decide) hj] at q
  simp only [test,Bool.and_eq_true]
  exact q
end MC.Plane
