import StripRoute
import Contact
import Innovations
import BeltExact

namespace MC.Peel
open MC.Cut MC.Cut.Strip MC.Footprint MC.Reverse
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {F : List Gate} {i : Nat}

def charged (A : Mask) (g : Gate) := decide (g.1 &&& A ≠ 0 ∧ g.2 &&& A ≠ 0 ∧ val g &&& A ≠ 0)
def pair (i : Nat) := stripe i ||| stripe (i+1)
def pack (i : Nat) (x : Mask) := nib (i+1) x ++ nib i x

private theorem packZero (h : i ∈ [0,1,2,3,4,5,6]) (x : Mask) :
    pack i x = 0 ↔ x &&& pair i = 0 := by
  simp at h
  unfold pack nib pair stripe
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> bv_decide

private theorem packVal (i : Nat) (g : Gate) :
    pack i (val g) = pack i g.1 ^^^ pack i g.2 := by
  unfold pack val
  rw [nibXor,nibXor,BitVec.xor_append]

private theorem table : ∀ i ∈ [0,1,2,3,4,5,6],
    inputs.map (pack i) ⊆ Belt.basis ∧ Belt.targets ⊆ outputs.map (pack i) := by native_decide

private def extra (v : Belt.Val) := decide (v ∉ Belt.targets)
private def vals (F : List Gate) (i : Nat) := (F.filter (charged (pair i))).map (fun g => pack i (val g))

/-- Project any submitted program to an ordinary adjacent pair. Count only gates
with nonzero operands and result in the projection. -/
theorem first18 (p : Computes F) (s : i ∈ [0,1,2,3,4,5,6]) :
    18 ≤ (F.filter (charged (pair i))).length := by
  let Y := vals F i
  let H := Y.filter extra
  have base (t) (m : t ∈ Belt.basis) : Belt.Reach H t ∧ (t ∈ Belt.basis ∨ t ∈ Y) :=
    ⟨.base m,.inl m⟩
  have reach (t) (m : t ∈ Belt.targets) : Belt.Reach H t ∧ t ∈ Y := by
    obtain ⟨x,k,rfl⟩ := List.mem_map.mp ((table i s).2 m)
    have w : Belt.Reach H (pack i x) ∧ (pack i x ∈ Belt.basis ∨ pack i x ∈ Y) := by
      apply ancestors (P:=fun x => Belt.Reach H (pack i x) ∧ (pack i x ∈ Belt.basis ∨ pack i x ∈ Y))
        p.1 _ _ (p.2 _ k)
      · intro x mx _
        exact base _ ((table i s).1 (List.mem_map.mpr ⟨x,mx,rfl⟩))
      intro g mg l r
      by_cases z : pack i (val g) = 0
      · rw [z]; exact base 0 (by decide)
      by_cases a : pack i g.1 = 0
      · rw [packVal,a]; simpa using r
      by_cases b : pack i g.2 = 0
      · rw [packVal,b]; simpa using l
      have j : pack i (val g) ∈ Y := List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨mg,decide_eq_true
        ⟨mt (packZero s _).mpr a,mt (packZero s _).mpr b,mt (packZero s _).mpr z⟩⟩,rfl⟩
      refine ⟨?_,.inr j⟩
      rw [packVal];apply Belt.Reach.step l.1 r.1
      rw [←packVal]
      by_cases v : pack i (val g) ∈ Belt.targets
      · exact .inl v
      exact .inr (List.mem_filter.mpr ⟨j,decide_eq_true v⟩)
    exact ⟨w.1,w.2.resolve_left ((show ∀ t ∈ Belt.targets, t ∉ Belt.basis by decide) _ m)⟩
  have extras := Belt.lower H (fun t m => (reach t m).1)
  have n := subLen (ys:=Y.filter (fun v => !extra v)) (by decide : Belt.targets.Nodup)
    (fun t m => List.mem_filter.mpr ⟨(reach t m).2,by simp [extra,m]⟩)
  have c : H.length + (Y.filter (fun v => !extra v)).length = Y.length := by
    unfold H
    generalize Y = L
    induction L with
    | nil => rfl
    | cons a L ih => cases e : extra a <;> simp [e] <;> omega
  have eq : Y.length = (F.filter (charged (pair i))).length := List.length_map _
  rw [show Belt.targets.length = 12 from rfl] at n
  omega
end MC.Peel
