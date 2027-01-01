import FoldTable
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

def project (t : Nat) (T : Mask) (f : Nib) (x : Mask) :=
  if dot f (nib t x) then x ^^^ T else x

theorem add (t : Nat) (T : Mask) (f : Nib) (x y : Mask) :
    project t T f (x ^^^ y) = project t T f x ^^^ project t T f y := by
  unfold project
  rw [(dotAdd f t).add x y]
  cases h : dot f (nib t x) <;> cases w : dot f (nib t y) <;> simp <;> bv_decide

theorem addExtras (b : Build F P) (w : t ∈ positions) (a : T ∈ stage F) (l : localTo t T)
    (K : List Nib) (h : ∀ v ∈ K, member (book F t) v) :
    ∃ Q, Build F Q ∧ (∀ v ∈ K, Replay.spread t v ^^^ T ∈ top Q) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + K.length := by
  induction K with
  | nil => exact ⟨P,b,by simp,by simp⟩
  | cons v K ih =>
    obtain ⟨R,c,k,e⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    have u : Replay.spread t v ∈ top R := List.mem_cons.mpr
      ((List.mem_cons.mp ((index F t v).mp (h _ List.mem_cons_self))).imp_right fun m => c.cover m)
    have law : ∀ j ∈ positions, ∀ z : Nib, localTo j (Replay.spread j z) := by unfold localTo;native_decide
    have q := law _ w v
    have z : singleLane (Replay.spread t v ^^^ T) :=
      laneOf w (by unfold localTo at *;bv_decide)
    obtain ⟨Q,d,y,m,n⟩ := c.extendBase u (List.mem_cons_of_mem _ (c.cover a)) z
    refine ⟨Q,d,?_,by rw [List.length_cons];omega⟩
    intro i r;rcases List.mem_cons.mp r with rfl|r
    · exact m
    exact y.base (k _ r)

theorem supply (p : Valid F) (w : t ∈ positions) (a : T ∈ stage F) (l : localTo t T) (f : Nib) :
    ∃ P, Build F P ∧ (∀ x ∈ stage F, project t T f x ∈ top P) ∧
      Bundle.totalCost P ≤ kept F + (extra (book F t) (nib t T) f).length := by
  obtain ⟨R,b,c⟩ := beginBuild p
  obtain ⟨P,d,k,m⟩ := addExtras b w a l (extra (book F t) (nib t T) f)
    (fun _ h => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (List.mem_filter.mp h).2).1).1)
  refine ⟨P,d,?_,by omega⟩
  intro x s;unfold project;split
  case isFalse => exact List.mem_cons_of_mem _ (d.cover s)
  next z =>
    have nz : nib t x ≠ 0 := by intro e;rw [e] at z;simp [dot] at z
    have eq := spreadEq w ((stageInfo p.fr).2.2.1 _ s _ w nz)
    by_cases h : member (book F t) (nib t x ^^^ nib t T)
    · rw [index,spreadXor _ w,eq,spreadEq w l] at h
      exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right fun y => d.cover y)
    have nh : member (book F t) (nib t x) := by rw [index,eq];exact List.mem_cons_of_mem _ s
    have all : ∀ x : Nib, x ∈ keys := by decide
    have y := k (nib t x) (List.mem_filter.mpr ⟨all _,by simp [nh,z,h]⟩)
    rwa [eq] at y

end
end MC.Cut.Strip.Fold
