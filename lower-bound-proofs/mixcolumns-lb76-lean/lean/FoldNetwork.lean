import FoldMixed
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

open Classical
/-- The affected block sees none of stripe t. The imported masks
can occupy a subspace of dimension larger than one. -/
structure Net (F : List Gate) (r t : Nat) (W : Mask → Prop) : Prop where
  prof : Portals.Profile F r t t W
  lane : ∀ a ∈ arrivals F r, localTo t (signal F a)
  outside : ∀ i ∈ positions, block i = r → ¬Portals.view i t

def erase (t : Nat) (x : Mask) := x &&& ~~~(stripe t)
def bothSides (F : List Gate) (r : Nat) (x : Mask) :=
  x ∉ stage F ∧ (∃ i ∈ positions, block i = r ∧ usedAt F i x) ∧
    ∃ j ∈ positions, block j ≠ r ∧ usedAt F j x

def fixed (F : List Gate) (r t : Nat) (x : Mask) :=
  bothSides F r x ∧ erase t x = x
def splitAtMask (F : List Gate) (r t : Nat) (x : Mask) :=
  bothSides F r x ∧ erase t x ≠ x
def endpoint (F : List Gate) (r t : Nat) (h : Gate) :=
  splitAtMask F r t (val h) ∧ ¬∃ g ∈ F, splitAtMask F r t (val g) ∧ Child h g
def tails (F : List Gate) (r t : Nat) :=
  F.filter fun h => decide (endpoint F r t h)
def targets (F : List Gate) (r t : Nat) := (tails F r t).map (fun h => erase t (val h))
def cut (F : List Gate) (r t : Nat) : Selection :=
  fun x y => bothSides F r x ∧ y = erase t x

theorem Net.dark (q : Net F r t W) (s : i ∈ positions) :
    Portals.dark r t t i ↔ block i = r := by
  constructor
  · exact fun h => beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  intro e;simp [Portals.dark,hiddenAt,e,q.outside _ s e]

theorem Net.invisible (q : Net F r t W) (s : i ∈ positions) (k : block i = r) :
    Lens.window i &&& stripe t = 0 :=
  (show ∀ i ∈ positions, ∀ t ∈ positions,
    ¬Portals.view i t → Lens.window i &&& stripe t = 0 by native_decide)
    _ s _ q.prof.fault.left (q.outside _ s k)

theorem Net.mask (q : Net F r t W) (s : i ∈ positions) (k : block i = r)
    (m : x ∈ wires F) (n : x ∉ stage F) (u : usedAt F i x) : seeAt i x = erase t x := by
  have a := Portals.span q.prof.ok (Ripple.oneSpace t) q.lane i s k _ m u n
  have v := q.invisible s k
  unfold localTo Flow.rest seeAt at a;unfold seeAt erase;bv_decide

theorem Net.light (q : Net F r t W) (s : i ∈ positions) (k : block i ≠ r)
    (m : x ∈ wires F) (n : x ∉ stage F) (u : usedAt F i x) : seeAt i x = x :=
  q.prof.clear s (fun a => k ((q.dark s).mp a)) m u n

theorem Net.pure (q : Net F r t W) (m : x ∈ wires F) (a : bothSides F r x) :
    singleLane (erase t x) := by
  obtain ⟨n,⟨i,s,b,u⟩,j,v,c,w⟩ := a
  rw [←q.mask s b m n u]
  exact Flow.overlap s v (by rw [b];exact Ne.symm c) (q.light v c m n w)

theorem Net.back (q : Net F r t W) (m : g ∈ F) (a : bothSides F r (val g))
    (n : x ∉ stage F) (l : x = g.1 ∨ x = g.2) : bothSides F r x := by
  obtain ⟨_,⟨i,s,b,u⟩,j,v,c,w⟩ := a
  obtain ⟨a,d⟩ := q.prof.ok.closed _ m i s u
  obtain ⟨e,h⟩ := q.prof.ok.closed _ m j v w
  exact ⟨n,⟨_,s,b,by rcases l with rfl|rfl <;> assumption⟩,_,v,c,
    by rcases l with rfl|rfl <;> assumption⟩

theorem Net.once (q : Net F r t W) : Once F (cut F r t) := by
  intro g m i u j v y z
  apply Classical.byContradiction;intro n
  have s := (List.mem_filter.mp u).1;have b := (List.mem_filter.mp v).1
  have a : Portals.dark r t t i ≠ Portals.dark r t t j := by
    rcases Nat.lt_or_gt_of_ne n with l|l
    · exact q.prof.opposed m u v l
    exact Ne.symm (q.prof.opposed m v u l)
  have w : val g ∈ wires F := tailVal (List.mem_map_of_mem m)
  by_cases h : Portals.dark r t t i
  · have l := (q.dark s).mp h
    exact y ⟨⟨nonstage u,⟨_,s,l,used u⟩,_,b,fun e => a (h.trans ((q.dark b).mpr e).symm),used v⟩,
      q.mask s l w (nonstage u) (used u)⟩
  have t1 := (q.dark b).mp (show Portals.dark r t t j from by
    cases k : Portals.dark r t t j <;> simp [k,h] at a ⊢)
  exact z ⟨⟨nonstage v,⟨_,b,t1,used v⟩,_,s,fun e => h ((q.dark s).mpr e),used u⟩,
    q.mask b t1 w (nonstage v) (used v)⟩

end
end MC.Cut.Strip.Fold
