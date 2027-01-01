import DropRepair7
import SevenCut
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {s k u v : Nat} {P : Bundle.Plan}

/-- Position 5 needs four adjacent pairs on stripe 4 and one XOR per output. -/
theorem restorePrev (b : Build [] P) (op : options s u v) (ek : k = shared s u v)
    (e : s = 5)
    (out : ∀ i ∈ positions, ∀ x ∈ primary (col i), trim s k i (id x) ∈ Bundle.stock P i) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ Paid Q id ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + 8 := by
  obtain ⟨Q,c,l,h,w⟩ := restoreIdExact b op ek out
  have m : missing (top P) (plan s k) ≤ (plan s k).length := List.length_filter_le _ _
  have t : k = 4 := by simp [ek,shared,e]
  have n : (plan s k).length + (positions.map (needed s)).sum = 8 := by rw [e,t];decide
  exact ⟨Q,c,l,h,by omega⟩

theorem buyThree (b : Build [] P) (L : Word) (low : L.length ≤ 3) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ (∀ x ∈ L, localTo 4 x → x ∈ top Q) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + 5 := by
  have ks : 4 ∈ positions := by decide
  let U := fun v => v ∈ L.map (nib 4) ∧ v ∉ atoms4
  let T := requests (setOfNibs U)
  have sub : T ⊆ L.map (nib 4) := fun _ h => ((inSet U _).mp h).1
  have nd : T.Nodup := (show keys.Nodup by decide).filter _
  have bound := subLen nd sub
  rw [List.length_map] at bound
  obtain ⟨Q,c,inc,sup,v⟩ := Seven.cover b ks (noAtoms U (fun _ h => h.2))
  change Bundle.totalCost Q ≤ Bundle.totalCost P + Seven.payment T.length at v
  rw [Seven.payment,if_pos (Nat.le_trans bound low)] at v
  refine ⟨Q,c,inc,?_,v⟩
  intro x m h
  rw [←spreadEq ks h]
  by_cases a : nib 4 x ∈ atoms4
  · exact inputTop c ((show ∀ u ∈ atoms4, spread 4 u ∈ (0:Mask)::inputs
      by native_decide) _ a)
  exact sup _ ((inSet U _).mpr ⟨List.mem_map_of_mem m,a⟩)

end
end MC.Cut.Strip.Fold.Triad.Drop
