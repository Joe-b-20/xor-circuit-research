import TriResult
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
open Classical Bridge
namespace Triad
variable {w s : Nat} {X Y Z : Mask} {a d : Spot} {f u v : Nib} {N : Nat}

def requests (D : BitVec 16) := keys.filter (member D)
def pad (D : BitVec 16) :=
  let rest := keys.filter (fun u => !atoms4.contains u && !member D u)
  requests D ++ rest.take (6 - (requests D).length)

def synth (i : Nat) (D : BitVec 16) := assemble i atoms4 (pad D) (max 6 (requests D).length)

theorem smallSets : ∀ D : BitVec 16, (D &&& 0x117) = 0 →
    ∀ i ∈ positions, let G := synth i D
    G.length ≤ max 6 (requests D).length ∧ readyList (0::inputs) G ∧
      ∀ u ∈ requests D, spread i u ∈ G.map val ++ (0:Mask)::inputs := by native_decide

theorem supplies (b : Build [] P) (s : i ∈ positions)
    {D : BitVec 16} (n : (D &&& 0x117) = 0) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ (∀ u ∈ requests D, spread i u ∈ top Q) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + max 6 (requests D).length := by
  obtain ⟨l,r,m⟩ := smallSets D n i s
  obtain ⟨Q,c,u,v,z⟩ := runList b (inputTop b) r
  exact ⟨Q,c,u,fun _ e => v (m _ e),by omega⟩

def setOfNibs (U : Nib → Prop) : BitVec 16 :=
  BitVec.ofBoolListLE (keys.map fun u => decide (U u))

theorem inSet (U : Nib → Prop) (u : Nib) : u ∈ requests (setOfNibs U) ↔ U u := by
  have law (b : Nib → Bool) (x : Nib) (m : x ∈ keys) :
      member (BitVec.ofBoolListLE (keys.map b)) x = b x := by
    simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at m
    unfold member;rw [BitVec.getLsbD_ofBoolListLE]
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [requests,List.mem_filter,setOfNibs,law _ _ (allKeys u)]
  simp [allKeys u]

theorem noAtoms (U : Nib → Prop) (m : ∀ u, U u → u ∉ atoms4) :
    setOfNibs U &&& 0x117 = 0 :=
  (show ∀ D : BitVec 16, (∀ u ∈ requests D, u ∉ atoms4) → D &&& 0x117 = 0 by native_decide)
    _ (fun u h => m u ((inSet U u).mp h))

theorem sixOnly (U : Nib → Prop) (m : ∀ u, U u → u ∉ atoms4) (v : globalCost false f = 5)
    (d : ∀ u, U u → dot f u = false) : (requests (setOfNibs U)).length ≤ 6 := by
  have nd := (show keys.Nodup by decide).filter (member (setOfNibs U))
  have sub : requests (setOfNibs U) ⊆ keys.filter (fun u => !atoms4.contains u && !dot f u) := by
    intro u h
    have y := (inSet U u).mp h
    exact List.mem_filter.mpr ⟨allKeys u,by simp [d u y,m u y]⟩
  exact Nat.le_trans (subLen nd sub) ((show ∀ f : Nib, globalCost false f = 5 →
    (keys.filter (fun u => !atoms4.contains u && !dot f u)).length ≤ 6 by native_decide) f v)

end Triad
end
end MC.Cut.Strip.Fold
