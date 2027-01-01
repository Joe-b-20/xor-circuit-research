import HarborPair
namespace MC.Cut.Strip.Harbor
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}
variable {l : Nat}
variable {Q : Bundle.Plan} {ρ : Mask → Mask} {E : Nat → Mask → Prop} {B : Nat → Nat}
variable {u v w : Gate} {α β : Mask → Bool}

theorem dedicatedBoth (p : Valid F) (f : affected F = [r]) (e : arrivals F r = [a,b'])
    (v : Hit F r a i) (w : Hit F r b' j) (k : block i ≠ block j) :
    Basic F a ∧ Basic F b' := by
  exact ⟨dedicated p f (by simp [e]) v w k,dedicated p f (a:=b') (b':=a) (by simp [e,or_comm]) w v (Ne.symm k)⟩

/-- A group without a donor or a receiver in its block. -/
structure Solo (r : Nat) : Prop where
  mem : r ∈ positions
  id : block r = r
  plain : ¬dropHigh r
  alone : ∀ i ∈ positions, block i = r → i = r
  noNext : r ≠ 0 ∧ r ≠ 3

def Live (F : List Gate) (r : Nat) (g : Gate) := g ∈ F ∧ r ∈ usesAt F g

theorem Solo.live (s : Solo r) (m : g ∈ F) (n : val g ∉ stage F)
    (h : usedAt F r (val g)) : Live F r g := by
  have u := charged s.mem h n
  rw [place,if_neg (fun a => s.plain a.1)] at u
  exact ⟨m,u⟩

theorem hereEarns (p : Valid F) (m : r ∈ blocks) {n : Nat} (z : Earns F r n) :
    88 + n ≤ routedCost F := by
  let d := fun j => if j = r then n else 0
  have h (j) : Earns F j (d j) := by
    unfold d;split
    next k => subst j;exact z
    exact ⟨_,ordinary p _,Nat.zero_le _⟩
  have l := additive p d h
  have t (L : List Nat) (u : r ∈ L) : n ≤ (L.map d).sum := by
    induction L with
    | nil => contradiction
    | cons j L ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp u with rfl|v
      · simp [d]
      have := ih v;omega
  have := t _ m;omega

end
end MC.Cut.Strip.Harbor
