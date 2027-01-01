import PathTime
import SpareFlow

namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Core.Trim
open Exterior (hit earlierHit)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F : List Gate} {T : List (Nib × Mask)} {v w k : Nib}

def corresponding (k : Nib) : Mask :=
  if k = 1 then row 2 else if k = 2 then row 10 else if k = 4 then row 18 else row 26

def feedMap (T : List (Nib × Mask)) (v : Nib) : Nib :=
  v ^^^ (if v &&& 1 = 0 then 0 else hit (row 2) T)
    ^^^ (if v &&& 2 = 0 then 0 else hit (row 10) T)
    ^^^ (if v &&& 4 = 0 then 0 else hit (row 18) T)
    ^^^ (if v &&& 8 = 0 then 0 else hit (row 26) T)

theorem mapZero (T : List (Nib × Mask)) : feedMap T 0 = 0 := by
  unfold feedMap; bv_decide

theorem mapFix (s : Exterior.single k) (h : hit (corresponding k) T = 0) : feedMap T k = k := by
  rcases s with rfl|rfl|rfl|rfl
  · change hit (row 2) T = 0 at h; unfold feedMap; bv_decide
  · change hit (row 10) T = 0 at h; unfold feedMap; bv_decide
  · change hit (row 18) T = 0 at h; unfold feedMap; bv_decide
  · change hit (row 26) T = 0 at h; unfold feedMap; bv_decide

theorem mapXor (T : List (Nib × Mask)) (v w : Nib) :
    feedMap T (v ^^^ w) = feedMap T v ^^^ feedMap T w := by
  unfold feedMap; bv_decide

private theorem earlier (h : Exterior.early F T) (s : Exterior.single k) (x : Mask)
    (m : hit x T &&& k ≠ 0) : stamp F x < stamp F (corresponding k) := by
  rcases s with rfl|rfl|rfl|rfl
  · exact earlierHit _ _ _ _ (fun _ v => (h _ v).1) m
  · exact earlierHit _ _ _ _ (fun _ v => (h _ v).2.1) m
  · exact earlierHit _ _ _ _ (fun _ v => (h _ v).2.2.1) m
  · exact earlierHit _ _ _ _ (fun _ v => (h _ v).2.2.2) m

/-- The earliest nonzero coordinate cannot be cancelled by a strictly
earlier coordinate. Induct on its stamp. -/
theorem mapKernel (h : Exterior.early F T) (e : feedMap T v = 0) : v = 0 := by
  have vanish (n : Nat) (k : Nib) (s : Exterior.single k) (t : stamp F (corresponding k) = n) :
      v &&& k = 0 := by
    induction n using Nat.strongRecOn generalizing k with
    | ind n ih =>
      have source (i : Nib) (u : Exterior.single i) :
          hit (corresponding i) T &&& k ≠ 0 → v &&& i = 0 := by
        intro nz
        exact ih _ (by rw [← t]; exact earlier h s _ nz) i u rfl
      have a : hit (row 2) T &&& k ≠ 0 → v &&& 1 = 0 := source 1 (.inl rfl)
      have b : hit (row 10) T &&& k ≠ 0 → v &&& 2 = 0 := source 2 (.inr (.inl rfl))
      have c : hit (row 18) T &&& k ≠ 0 → v &&& 4 = 0 := source 4 (.inr (.inr (.inl rfl)))
      have d : hit (row 26) T &&& k ≠ 0 → v &&& 8 = 0 := source 8 (.inr (.inr (.inr rfl)))
      unfold feedMap at e;bv_decide
  have a := vanish _ 1 (.inl rfl) rfl
  have b := vanish _ 2 (.inr (.inl rfl)) rfl
  have c := vanish _ 4 (.inr (.inr (.inl rfl))) rfl
  have d := vanish _ 8 (.inr (.inr (.inr rfl))) rfl
  bv_decide

theorem mapInject (h : Exterior.early F T) {v w : Nib} (e : feedMap T v = feedMap T w) : v = w := by
  have z : feedMap T (v ^^^ w) = 0 := by rw [mapXor,e];bv_decide
  have := mapKernel h z
  bv_decide
end MC.Cut.Strip.Fold.Triad.TwoHoles
