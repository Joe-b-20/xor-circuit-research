import PaletteBase
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
/-- Combine every request at a wire. The merge history, including
the signature of every proper partial merge, is part of the witness. -/
theorem joinAll (s : Nib) (T : List (Nib × Mask))
    (p : Reach (s :: (T.map Prod.fst ++ X)) U) (m : s ∈ U) :
    ∃ V, U ⊆ V ∧ s ^^^ mass T ∈ V ∧ Reach ((s ^^^ mass T) :: X) V := by
  induction T generalizing s U with
  | nil => exact ⟨U,List.Subset.refl _,by simpa [mass,observe] using m,
      by simpa [mass,observe] using p⟩
  | cons a T ih =>
    obtain ⟨b,y⟩ := a
    have pair : Reach (s::b::(T.map Prod.fst ++ X)) U := p
    obtain ⟨V,d,g,k⟩ := ih _ pair.merge List.mem_cons_self
    rw [show mass ((b,y)::T) = b ^^^ mass T by rfl,←BitVec.xor_assoc]
    exact ⟨V,fun _ t => d (List.mem_cons_of_mem _ t),g,k⟩

structure State (T : List (Nib × Mask)) (U : List Nib) : Prop where
  reach : Reach (T.map Prod.fst) U
  zero : (0 : Nib) ∈ U
  live : T.map Prod.fst ⊆ U

theorem nextState (x y : Mask) (p : State T U) :
    ∃ V, U ⊆ V ∧ hit x T ∈ V ∧ State (moved x y T) V := by
  have eq : (T.map Prod.fst).Perm
      ((atX x T).map Prod.fst ++ (rest x T).map Prod.fst) := by
    rw [← List.map_append]
    exact (List.filter_append_perm (fun a => a.2 == x) T).symm.map Prod.fst
  have q := p.reach.perm eq
  have old (a) (m : a ∈ (rest x T).map Prod.fst) :=
    p.live (eq.symm.subset (List.mem_append_right _ m))
  rw [moved,←massHit]
  cases e : atX x T with
  | nil =>
    rw [e,List.map_nil,List.nil_append] at q
    rw [if_pos (show mass [] = 0 by rfl)]
    exact ⟨U,List.Subset.refl _,p.zero,q,p.zero,fun a => old a⟩
  | cons a t =>
    rw [e,List.map_cons,List.cons_append] at q
    have u : a.1 ∈ U := p.live (List.mem_map_of_mem (List.mem_filter.mp
      (show a ∈ atX x T by rw [e];simp)).1)
    obtain ⟨V,h,l,z⟩ := joinAll _ _ q u
    have r : mass (a::t) = a.1 ^^^ mass t := by cases a;rfl
    rw [r]
    refine ⟨V,h,l,?_⟩
    split
    · rename_i f
      rw [f] at z
      exact ⟨z.drop,h p.zero,fun a m => h (old a m)⟩
    refine ⟨z,h p.zero,?_⟩
    intro b m
    rcases List.mem_cons.mp m with rfl|j
    · exact l
    exact h (old b j)

def recorded (T : List (Nib × Mask)) (U : List Nib) := T.map Prod.fst ⊆ U
theorem recordCons {a : Nib × Mask} (h : a.1 ∈ U) (k : recorded T U) :
    recorded (a::T) U := by
  intro b m;rcases List.mem_cons.mp m with rfl|t
  · exact h
  exact k t

/-- Each link connects two equal projected roots. -/
def link (R : Word) (z : Mask) := ∃ a ∈ R, ∃ b ∈ R, key a = key b ∧ z = a ^^^ b

def excess : Word → Nat
  | [] => 0
  | x::xs => (if key x ∈ xs.map key then 1 else 0) + excess xs

def over (F : List Gate) := excess (base F)

theorem excess_zero : excess R = 0 ↔ (R.map key).Nodup := by
  induction R with
  | nil => simp [excess]
  | cons x xs ih => simp [excess,ih]

theorem shrink (x y : Mask) (sub : supported T (x::R)) (z : hit x T = 0 ∨ y ∈ R) :
    supported (moved x y T) R := by
  intro a m
  have k (j : a ∈ rest x T) : a.2 ∈ R := by
    obtain ⟨u,v⟩ := List.mem_filter.mp j
    exact (List.mem_cons.mp (sub _ u)).resolve_left (bne_iff_ne.mp v)
  unfold moved at m;split at m
  · exact k m
  rename_i n
  rcases List.mem_cons.mp m with rfl|t
  · exact z.resolve_left n
  exact k t

theorem moveBal (h : balanced T) (e : key x = key y) : balanced (moved x y T) := by
  intro z
  rw [moveRead (by rw [e])]
  exact h _
end MC.Cut.Strip.Fold.Triad.Exterior
