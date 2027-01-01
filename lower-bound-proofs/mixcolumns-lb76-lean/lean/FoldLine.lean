import FoldSupply
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}

open Classical
structure Line (F : List Gate) (r t : Nat) (T : Mask) : Prop where
  good : Valid F
  focus : affected F = [r]
  st : T ∈ stage F
  pos : t ∈ positions
  lane : localTo t T
  imports : ∀ a ∈ arrivals F r, signal F a = T
  edge : t = 7 → r = 2

theorem Line.profile (q : Line F r t T) : Portals.Profile F r t t (EitherZero T) := by
  refine ⟨q.good,q.focus,monoFault q.pos ⟨.inl rfl,fun a b => xorClosed a b⟩ ?_ ?_,
    fun a m => .inr (q.imports a m)⟩
  · rintro _ (rfl|rfl)
    · simp [localTo]
    exact q.lane
  intro x h n;rw [Or.resolve_left h n];exact q.st

theorem Line.ne (q : Line F r t T) : T ≠ 0 := by
  obtain ⟨_,a,m⟩ := firstArrival q.good q.focus
  rw [←q.imports a m];exact (arrival.mp m).2.2.2

theorem nibEmpty (h : t ∈ positions) (m : x &&& stripe t = 0) : nib t x = 0 := by
  have a := List.mem_range.mp h
  have c : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
  unfold nib stripe at *
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> bv_decide

theorem touch (s : i ∈ positions) (w : t ∈ positions) (h : ¬Portals.view i t) (x : Mask) :
    nib t (seeAt i x) = 0 := by
  have z : ∀ i ∈ positions, ∀ t ∈ positions, ¬Portals.view i t → Lens.window i &&& stripe t = 0 :=
    by native_decide
  apply nibEmpty w;rw [seeAt,BitVec.and_assoc,z _ s _ w h];simp

theorem Line.fits (q : Line F r t T) (c : dot f (nib t T)) (m : x ∈ wires F)
    (n : x ∉ stage F) : Fits F x (project t T f x) := by
  intro i s u
  by_cases h : Portals.view i t
  · have b : ¬Portals.dark r t t i := by simp [Portals.dark,hiddenAt,h]
    have y := q.profile.clear s b m u n
    have v := (viewLaw s q.pos q.lane).trans (if_pos h)
    unfold project;split
    · unfold seeAt at v y ⊢;bv_decide
    exact y
  have y : EitherZero T (Flow.rest i x) := by
    by_cases b : Portals.dark r t t i
    · exact q.profile.part s b m u n
    exact .inl (by simp [Flow.rest,q.profile.clear s b m u n])
  have v := touch s q.pos h x
  have z : project t T f (seeAt i x) = seeAt i x := by simp [project,v,dot]
  have e : project t T f x = seeAt i x := by
    rcases y with b|b
    · unfold Flow.rest at b;exact (congrArg (project t T f) (show x = seeAt i x by bv_decide)).trans z
    have l := add t T f x (seeAt i x)
    unfold Flow.rest at b;rw [b,z,show project t T f T = 0 from by simp [project,c]] at l
    bv_decide
  rw [e];unfold seeAt;bv_decide

/-- Protect the group whose output stripe is also the reduction stripe.
The only application with t = 7 has affected block 2. -/
def shield (F : List Gate) (t : Nat) (x : Mask) := t = 7 ∧ usedAt F 7 x

theorem Line.separate (q : Line F r t T) (m : x ∈ wires F) (n : x ∉ stage F)
    (nz : x ≠ 0) (h : shield F t x) (s : i ∈ positions) (u : usedAt F i x) : i = 7 := by
  obtain ⟨rfl,h⟩ := h
  obtain rfl := q.edge rfl
  have a : 7 ∈ positions := by decide
  have b : ¬Portals.dark 2 7 7 7 := by decide
  by_cases d : Portals.dark 2 7 7 i
  · have k : ∀ j ∈ positions, Portals.dark 2 7 7 j → j = 2 := by native_decide
    obtain rfl := k i s d
    have y := q.profile.clear a b m h n
    have w : Lens.window 2 &&& Lens.window 7 = 0 := by decide
    have e : seeAt 2 x = 0 := by unfold seeAt at y ⊢;bv_decide
    have v := q.profile.part s d m u n
    have l : x = T := by
      have w : Flow.rest 2 x = x := by simp [Flow.rest,e]
      rw [w] at v;exact Or.resolve_left v nz
    exact (n (l.symm ▸ q.st)).elim
  have y := List.mem_range.mp s
  apply Classical.byContradiction;intro z
  have k := ((q.profile.together s a (by omega) d b m u h).resolve_left n).1
  omega

end
end MC.Cut.Strip.Fold
