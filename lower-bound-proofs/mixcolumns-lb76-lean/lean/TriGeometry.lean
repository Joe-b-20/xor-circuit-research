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

variable {u v : Nat}

def shared (s u v : Nat) :=
  if s = 2 then (if u = 0 ∨ v = 0 then 1 else 2) else if s = 5 then 4 else 7

def options (s u v : Nat) :=
  (s=0 ∧ (((u=2 ∧ v=3) ∨ (v=2 ∧ u=3)) ∨ ((u=2 ∧ v=4) ∨ (v=2 ∧ u=4)) ∨ ((u=3 ∧ v=4) ∨ (v=3 ∧ u=4)))) ∨
  (s=2 ∧ (((u=0 ∧ v=7) ∨ (v=0 ∧ u=7)) ∨ ((u=3 ∧ v=4) ∨ (v=3 ∧ u=4)) ∨ ((u=3 ∧ v=7) ∨ (v=3 ∧ u=7)) ∨ ((u=4 ∧ v=7) ∨ (v=4 ∧ u=7)))) ∨
  (s=3 ∧ ((u=0 ∧ v=1) ∨ (v=0 ∧ u=1))) ∨
  (s=5 ∧ (((u=2 ∧ v=3) ∨ (v=2 ∧ u=3)) ∨ ((u=2 ∧ v=7) ∨ (v=2 ∧ u=7)) ∨ ((u=3 ∧ v=7) ∨ (v=3 ∧ u=7)))) ∨
  (s=7 ∧ (((u=0 ∧ v=1) ∨ (v=0 ∧ u=1)) ∨ ((u=2 ∧ v=3) ∨ (v=2 ∧ u=3)) ∨ ((u=2 ∧ v=4) ∨ (v=2 ∧ u=4)) ∨ ((u=3 ∧ v=4) ∨ (v=3 ∧ u=4))))

theorem keyIn (s u v : Nat) : shared s u v ∈ positions := by
  unfold shared;split
  · split <;> decide
  split <;> decide

set_option synthInstance.maxSize 4096
local instance (s u v : Nat) : Decidable (options s u v) := by unfold options; infer_instance

theorem crossing : ∀ i ∈ positions, ∀ j ∈ positions, ∀ u ∈ positions, ∀ v ∈ positions,
    u ≠ v → ¬Portals.view i u → ¬Portals.view i v → Portals.view j u → Portals.view j v →
      block i ≠ block j ∧ (Lens.window i &&& Lens.window j ≠ 0 →
        options (block i) u v ∧ localTo (shared (block i) u v) (Lens.window i &&& Lens.window j)) := by
  unfold localTo;native_decide

structure DuoData (F : List Gate) (s t u v : Nat) (X Y Z : Mask) : Prop where
  ok : Valid F
  tp : t ∈ positions
  up : u ∈ positions
  vp : v ∈ positions
  diff : u ≠ v
  nl : t ≠ 7
  lx : localTo t X
  ly : localTo u Y
  lz : localTo v Z
  fx : Foreign F X
  fy : Foreign F Y
  fz : Foreign F Z
  xy : X ≠ Y
  xz : X ≠ Z
  incoming : ∀ a ∈ arrivals F s, Portals.signal F a = Y ^^^ Z
  others : ∀ j, j ≠ s → ∀ a ∈ arrivals F j, Portals.signal F a = X

theorem DuoData.rest (d : DuoData F s t u v X Y Z) (a : i ∈ positions) (e : block i = s)
    (m : x ∈ wires F) (n : x ∉ stage F) (h : usedAt F i x) :
    Flow.rest i x = 0 ∨ Flow.rest i x = Y ^^^ Z := by
  have l : Space (fun x => x = 0 ∨ x = Y ^^^ Z) :=
    ⟨.inl rfl,by intro x y a b;bv_decide⟩
  exact Portals.span d.ok l (fun a h => .inr (d.incoming a h)) _ a e _ m h n

theorem seePair (a : i ∈ positions) (b : u ∈ positions) (c : v ∈ positions)
    (y : localTo u Y) (z : localTo v Z) (ny : Y ≠ 0) (nz : Z ≠ 0) (diff : u ≠ v)
    (k : seeAt i (Y ^^^ Z) = Y ^^^ Z) : Portals.view i u ∧ Portals.view i v := by
  have l := stripeApart b c diff
  have q : Y ≠ Z := by unfold localTo at y z;bv_decide
  have o : seeAt i Y ^^^ seeAt i Z = Y ^^^ Z := by unfold seeAt at *;bv_decide
  rw [viewLaw a b y,viewLaw a c z] at o
  split at o <;> split at o <;> first | exact ⟨by assumption,by assumption⟩ | exfalso;bv_decide

theorem DuoData.blind (d : DuoData F s t u v X Y Z) (a : i ∈ positions)
    (h : Flow.rest i x = Y ^^^ Z) : ¬Portals.view i u ∧ ¬Portals.view i v := by
  have l := stripeApart d.up d.vp d.diff
  have y := d.ly;have z := d.lz
  have ny := d.fy.1;have nz := d.fz.1
  have q : Y ≠ Z := by unfold localTo at y z;bv_decide
  have o : seeAt i Y ^^^ seeAt i Z = 0 := by unfold Flow.rest seeAt at *;bv_decide
  rw [viewLaw a d.up y,viewLaw a d.vp z] at o
  split at o <;> split at o <;> first | exact ⟨by assumption,by assumption⟩ | exfalso;bv_decide

theorem DuoData.aligned (d : DuoData F s t u v X Y Z) (l : Lin ρ) (kill : ρ X = 0) :
    Aligned F ρ := by
  intro x m n i a j b h k e
  by_cases w : block i = s
  · have same {i j} (a : i ∈ positions) (b : j ∈ positions) (e : block i = block j)
        (o : Flow.rest i x = Y ^^^ Z) (g : Flow.rest j x = 0) : False := by
      have y := d.blind a o
      have z : seeAt j (Y ^^^ Z) = Y ^^^ Z := by unfold Flow.rest seeAt at *;bv_decide
      have r := seePair b d.up d.vp d.ly d.lz d.fy.1 d.fz.1 d.diff z
      exact (crossing _ a _ b _ d.up _ d.vp d.diff y.1 y.2 r.1 r.2).1 e
    rw [l.comm _ a,l.comm _ b];apply congrArg ρ
    rcases d.rest a w m n h with o|o <;> rcases d.rest b (e.symm.trans w) m n k with g|g
    · unfold Flow.rest at *;bv_decide
    · exact (same b a e.symm g o).elim
    · exact (same a b e o g).elim
    unfold Flow.rest at *;bv_decide
  have clear (q) (m : q ∈ arrivals F (block i)) : ρ (Portals.signal F q) = 0 := by
    rw [d.others _ w _ m,kill]
  exact (l.fit d.ok clear a rfl m n h).trans (l.fit d.ok clear b e.symm m n k).symm

end Triad
end
end MC.Cut.Strip.Fold
