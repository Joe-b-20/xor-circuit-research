import FoldPrice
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

def globalCost (last : Bool) (f : Nib) :=
  if last then 4 * side f + diag f else side f + diag f

theorem globalCount : ∀ t ∈ positions, ∀ f : Nib,
    (positions.map (repairAt 8 t f)).sum = globalCost (t == 7) f := by native_decide

theorem globalTable : ∀ D : BitVec 16, atoms4.all (member D) →
    ∀ u : Nib, member D u → u ≠ 0 → ∃ f : Nib, dot f u ∧
    (extra D u f).length + globalCost true f ≤ 13 := by native_decide

open Classical

/-- No restriction on the number of blocks, forks, or gates.
All nonzero arrivals are copies of one stage value. -/
structure Global (F : List Gate) (t : Nat) (T : Mask) : Prop where
  good : Valid F
  st : T ∈ stage F
  pos : t ∈ positions
  lane : localTo t T
  ne : T ≠ 0
  imports : ∀ r, ∀ a ∈ arrivals F r, signal F a = T

theorem Global.part (q : Global F t T) (s : i ∈ positions) (m : x ∈ wires F)
    (n : x ∉ stage F) (u : usedAt F i x) : EitherZero T (Flow.rest i x) :=
  Portals.span q.good (r:=block i) (D:=EitherZero T) ⟨.inl rfl,fun h k => xorClosed h k⟩
    (fun _ a => .inr (q.imports _ _ a)) _ s rfl _ m u n

theorem Global.light (q : Global F t T) (s : i ∈ positions) (m : x ∈ wires F)
    (n : x ∉ stage F) (u : usedAt F i x) (h : seeAt i T ≠ 0) : seeAt i x = x := by
  have b := q.part s m n u
  rcases b with y|y
  · unfold Flow.rest at y;bv_decide
  apply False.elim;apply h;rw [←y];unfold Flow.rest seeAt;bv_decide

theorem Global.policy (q : Global F t T) : Policy F 8 t T := by
  refine ⟨q.good,q.pos,q.st,q.lane,?_,?_⟩
  · intro x _ _ _ h;have : 8=7 := h.1;omega
  intro f c x m n i s u
  have y := q.part s m n u
  rw [image,mode,if_neg (show ¬shield F 8 x from fun h => by have : 8=7 := h.1;omega)]
  by_cases h : Portals.view i t
  · have v := (viewLaw s q.pos q.lane).trans (if_pos h)
    have z := q.light s m n u (by rw [v];exact q.ne)
    unfold project;split
    · unfold seeAt at v z ⊢;bv_decide
    exact z
  have v := touch s q.pos h x
  have z : project t T f (seeAt i x) = seeAt i x := by simp [project,v,dot]
  have e : project t T f x = seeAt i x := by
    rcases y with b|b
    · unfold Flow.rest at b;exact (congrArg (project t T f) (show x = seeAt i x by bv_decide)).trans z
    have a := add t T f x (seeAt i x)
    unfold Flow.rest at b;rw [b,z,show project t T f T = 0 from by simp [project,c]] at a
    bv_decide
  rw [e];unfold seeAt;bv_decide

theorem Global.price (q : Global F t T) :
    88 + (F.filter (spare F 8 T)).length ≤ F.length + (if t = 7 then 13 else 7) := by
  have m : member (book F t) (nib t T) := by
    rw [index,spreadEq q.pos q.lane];exact List.mem_cons_of_mem _ q.st
  have n : nib t T ≠ 0 := by
    intro h
    have y := MC.Cut.extract t q.pos T 0 (h.trans (nib0 t).symm)
    rw [show T &&& stripe t = T from q.lane] at y
    exact q.ne (by simpa using y)
  by_cases z : t = 7
  · obtain ⟨f,c,v⟩ := globalTable _ (fixes _ q.pos _ q.good) _ m n
    have h := q.policy.price c
    rw [globalCount _ q.pos,show (t == 7) = true from beq_iff_eq.mpr z] at h
    rw [if_pos z];omega
  obtain ⟨f,c,v⟩ := catalogue _ (fixes _ q.pos _ q.good) _ m n false
  have h := q.policy.price c
  rw [globalCount _ q.pos,show (t == 7) = false by simp [z]] at h
  rw [if_neg z]
  change _ + (side f + diag f) ≤ (if atoms4.contains (nib t T) then 6 else 7) at v
  change _ ≤ _ + (side f + diag f) at h
  split at v <;> omega

theorem Global.incoming (q : Global F t T) (m : a ∈ arrivals F r) :
    a.2 ∈ F.filter (spare F 8 T) := by
  obtain ⟨w,u,_⟩ := arrival.mp m
  refine List.mem_filter.mpr ⟨w,decide_eq_true ⟨nonstage u,.inr (.inl ⟨?_,?_⟩)⟩⟩
  · intro h;have : 8=7 := h.1;omega
  have e := q.imports _ _ m
  have y := q.st;rw [←e] at y
  rcases singleRaw q.good m y with ⟨l,h⟩|⟨l,h⟩
  · exact .inr (by simpa [Portals.signal,Flow.incoming,l,h] using e)
  exact .inl (by simpa [Portals.signal,Flow.incoming,l,h] using e)

theorem Global.lower (q : Global F t T) (r : Nat) :
    88 + (arrivals F r).length ≤ F.length + (if t = 7 then 13 else 7) := by
  have v : Ripple.InStripe F r t := fun a m => by rw [q.imports r _ m];exact q.lane
  have nd : ((arrivals F r).map Prod.snd).Nodup := injMapND ((slotsDistinct q.good).filter _)
    (fun _ m _ n h => Ripple.noDuplicate q.good q.pos v m n h)
  have h : (arrivals F r).map Prod.snd ⊆ F.filter (spare F 8 T) := by
    intro g a;obtain ⟨x,m,rfl⟩ := List.mem_map.mp a;exact q.incoming m
  have e := subLen nd h;rw [List.length_map] at e
  have := q.price;omega

end
end MC.Cut.Strip.Fold
