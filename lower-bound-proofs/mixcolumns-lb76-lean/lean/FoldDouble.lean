import FoldZoneList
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
variable {W : Mask → Prop}
variable {w : Nat} {X Y : Mask}
open Classical

def double (t w : Nat) (X Y : Mask) (f u : Nib) (x : Mask) :=
  project t X f x ^^^ project w Y u x ^^^ x

theorem doubleAdd (t w : Nat) (X Y : Mask) (f u : Nib) (x y : Mask) :
    double t w X Y f u (x ^^^ y) = double t w X Y f u x ^^^ double t w X Y f u y := by
  unfold double;rw [add,add];bv_decide

theorem otherNib (a : t ∈ positions) (b : w ∈ positions) (z : t ≠ w)
    (m : localTo t X) : nib w X = 0 := by
  have := stripeApart a b z;apply nibEmpty b;unfold localTo at m;bv_decide

theorem zeroBoth (a : t ∈ positions) (b : w ∈ positions) (z : t ≠ w)
    (m : localTo t X) (n : localTo w Y) (h : dot f (nib t X)) (l : dot u (nib w Y)) :
    double t w X Y f u X = 0 ∧ double t w X Y f u Y = 0 := by
  simp [double,project,h,l,otherNib a b z m,otherNib b a (Ne.symm z) n];simp [dot]

theorem projectedLight (a : t ∈ positions) (b : localTo t X) (s : i ∈ positions)
    (f : Nib) (x : Mask) : seeAt i (project t X f (seeAt i x)) = project t X f (seeAt i x) := by
  by_cases e : Portals.view i t
  · have z := (viewLaw s a b).trans (if_pos e)
    unfold project;split <;> unfold seeAt at z ⊢ <;> bv_decide
  unfold project;rw [if_neg (show ¬dot f (nib t (seeAt i x)) by rw [touch s a e];simp [dot])];unfold seeAt;bv_decide

theorem doubleFits (p : Valid F) (a : t ∈ positions) (b : w ∈ positions)
    (m : localTo t X) (n : localTo w Y)
    (z : ∀ r, ∀ k ∈ arrivals F r, plane X Y (signal F k))
    (hx : double t w X Y f u X = 0) (hy : double t w X Y f u Y = 0)
    (e : x ∈ wires F) (d : x ∉ stage F) : Fits F x (double t w X Y f u x) := by
  intro j s v
  have k := Portals.span p (r:=block j) (planeSpace X Y) (z _) _ s rfl _ e v d
  have l : double t w X Y f u (Flow.rest j x) = 0 := by
    rcases k with k|k|k|k <;> rw [k]
    · simp [double,project,dot,nib0]
    · exact hx
    · exact hy
    rw [doubleAdd,hx,hy];simp
  unfold Flow.rest at l;rw [doubleAdd] at l
  have y : double t w X Y f u x = double t w X Y f u (seeAt j x) := by bv_decide
  rw [y]
  have r := projectedLight a m s f x;have r1 := projectedLight b n s u x
  unfold double
  have idem : seeAt j (seeAt j x) = seeAt j x := by unfold seeAt;bv_decide
  generalize seeAt j x = M at r r1 idem ⊢
  unfold seeAt at r r1 idem ⊢;bv_decide

theorem growExtras (b : Build F P) (w : t ∈ positions) (a : T ∈ stage F) (l : localTo t T)
    (K : List Nib) (h : ∀ v ∈ K, member (book F t) v) :
    ∃ Q, Build F Q ∧ top P ⊆ top Q ∧ (∀ v ∈ K, Replay.spread t v ^^^ T ∈ top Q) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + K.length := by
  induction K with
  | nil => exact ⟨P,b,List.Subset.refl _,by simp,by simp⟩
  | cons v K ih =>
    obtain ⟨R,c,k1,k,e⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    have u : Replay.spread t v ∈ top R := List.mem_cons.mpr
      ((List.mem_cons.mp ((index F t v).mp (h _ List.mem_cons_self))).imp_right fun m => c.cover m)
    have law : ∀ j ∈ positions, ∀ z : Nib, localTo j (Replay.spread j z) := by unfold localTo;native_decide
    have q := law _ w v
    have z : singleLane (Replay.spread t v ^^^ T) :=
      laneOf w (by unfold localTo at *;bv_decide)
    obtain ⟨Q,d,y,m,n⟩ := c.extendBase u (List.mem_cons_of_mem _ (c.cover a)) z
    refine ⟨Q,d,k1.trans y.base,?_,by rw [List.length_cons];omega⟩
    intro i r;rcases List.mem_cons.mp r with rfl|r
    · exact m
    exact y.base (k _ r)

theorem moreSupply (b : Build F Q) (p : Valid F) (w : t ∈ positions) (a : T ∈ stage F) (l : localTo t T) (f : Nib) :
    ∃ P, Build F P ∧ top Q ⊆ top P ∧ (∀ x ∈ stage F, project t T f x ∈ top P) ∧
      Bundle.totalCost P ≤ Bundle.totalCost Q + (extra (book F t) (nib t T) f).length := by
  obtain ⟨P,d,h1,k,m⟩ := growExtras b w a l (extra (book F t) (nib t T) f)
    (fun _ h => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (List.mem_filter.mp h).2).1).1)
  refine ⟨P,d,h1,?_,by omega⟩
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
