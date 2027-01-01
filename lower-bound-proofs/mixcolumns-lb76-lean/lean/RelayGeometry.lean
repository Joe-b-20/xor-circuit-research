import RelayBorder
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
variable {w k : Nat} {X Y : Mask}
abbrev blind (r t : Nat) := ∀ i ∈ positions, block i = r → ¬Portals.view i t
abbrev separate (r t s w : Nat) :=
  ∀ i ∈ positions, block i = r → Portals.view i w →
    ∀ j ∈ positions, block j = s → Portals.view j t → Lens.window i &&& Lens.window j = 0
abbrev narrow (r t k : Nat) :=
  ∀ i ∈ positions, block i = r → ∀ j ∈ positions, block j ≠ r → Portals.view j t →
    Lens.window i &&& Lens.window j &&& stripe k = Lens.window i &&& Lens.window j
abbrev simpleSide (r t s w : Nat) :=
  blind r t ∧ blind s w ∧ separate r t s w ∧ ∃ k ∈ positions, narrow r t k
abbrev alternate (r t s w : Nat) := r = 2 ∧ t = 7 ∧ (w = 1 ∨ w = 2) ∧ s ≠ 2
instance (r t : Nat) : Decidable (blind r t) := by unfold blind;infer_instance
instance (r t s w : Nat) : Decidable (separate r t s w) := by unfold separate;infer_instance
instance (r t k : Nat) : Decidable (narrow r t k) := by unfold narrow;infer_instance
instance (r t s w : Nat) : Decidable (simpleSide r t s w) := by unfold simpleSide;infer_instance
instance (r t s w : Nat) : Decidable (alternate r t s w) := by unfold alternate;infer_instance
theorem geometry22 : ∀ a ∈ remaining,
    let r := a.1; let s := a.2.1; let t := a.2.2.1; let w := a.2.2.2
    simpleSide r t s w ∨ simpleSide s w r t ∨ alternate r t s w ∨ alternate s w r t := by
  dsimp only;native_decide

theorem reverseSep (h : separate r t s w) : separate s w r t := by
  intro i a b c j d e f
  rw [BitVec.and_comm];exact h _ d e f _ a b c

theorem bandGap (p : Valid F) (b : Band F r t X) (m : x ∈ wires F) (n : x ∉ stage F)
    (a : i ∈ positions) (k : block i = r) (u : usedAt F i x) (v : seeAt i x ≠ x) :
    Flow.rest i x = X :=
  (b.part p a k m n u).resolve_left (by unfold Flow.rest;bv_decide)

theorem facing (b : Band F r t X) (c : Band F s w Y) (a : i ∈ positions) (v : j ∈ positions)
    (d : X ≠ Y) (l : Flow.rest i x = X) (h : Flow.rest j x = Y)
    (o : ¬Portals.view i t) (_q : ¬Portals.view j w) : Portals.view j t := by
  apply Classical.byContradiction;intro z
  have e := (viewLaw v b.pos b.lane).trans (if_neg z)
  by_cases u : t = w
  · have f := (viewLaw a c.pos c.lane).trans (if_neg (show ¬Portals.view i w by rwa [←u]))
    apply d;unfold Flow.rest seeAt at *;bv_decide
  have y := stripeApart b.pos c.pos u
  have L := b.lane;have R := c.lane
  apply b.ne;unfold localTo at L R;unfold Flow.rest seeAt at l h e;bv_decide

open Classical
theorem originTarget (q : District F r t) (m : x ∈ targets F r t) :
    ∃ y ∈ wires F, y ∉ stage F ∧ ∃ i ∈ positions, block i = r ∧ usedAt F i y ∧
    x = seeAt i y ∧ x ≠ y ∧ ∃ j ∈ positions, block j ≠ r ∧ usedAt F j y := by
  obtain ⟨h,k,rfl⟩ := List.mem_map.mp m
  obtain ⟨u,v⟩ := List.mem_filter.mp k
  obtain ⟨⟨⟨n,⟨i,s,e,z⟩,o⟩,l⟩,_⟩ := of_decide_eq_true v
  have w : val h ∈ wires F := tailVal (List.mem_map_of_mem u)
  exact ⟨_,w,n,i,s,e,z,(q.mask s e w n z).symm,l,o⟩

abbrev apart (r s : Nat) := ∀ i ∈ positions, block i = r →
  ∀ j ∈ positions, block j = s → Lens.window i &&& Lens.window j = 0

instance (r s : Nat) : Decidable (apart r s) := by unfold apart;infer_instance

theorem reverseApart (h : apart r s) : apart s r := by
  intro i a u j v b;rw [BitVec.and_comm];exact h j v b i a u

theorem separatedTarget (p : Valid F) (h : ∀ i ∈ affected F, i = r ∨ i = s)
    (b : Band F r t X) (c : Band F s w Y) (d : X ≠ Y ∨ apart r s) (o : Hidden r t) (q : Hidden s w)
    (sep : separate r t s w) (m : x ∈ targets F r t) :
    x ∈ stage F ∨ singleLane x ∧ ∀ k, narrow r t k → localTo k x := by
  obtain ⟨y,u,n,i,a,e,l,rfl,z,j,v,f,g⟩ := originTarget (b.dist p o) m
  have G := bandGap p b u n a e l z
  by_cases k : seeAt j y = y
  · have t1 : Portals.view j t := by
      apply Classical.byContradiction;intro no
      have U := (viewLaw v b.pos b.lane).trans (if_neg no)
      apply b.ne;unfold Flow.rest seeAt at G k U;bv_decide
    refine .inr ⟨Flow.overlap a v (fun z => f (z.symm.trans e)) k,?_⟩
    intro k1 t2
    have l1 := t2 i a e j v f t1
    unfold localTo;unfold seeAt at k ⊢;bv_decide
  have J := (h _ (known p v u n g k)).resolve_left f
  have H := bandGap p c u n v J g k
  have d : X ≠ Y := by
    intro eq
    have Z := d.resolve_left (fun h => h eq) i a e j v J
    have u : y = X := by unfold Flow.rest seeAt at G H;bv_decide
    exact n (u.symm ▸ b.st)
  have t1 := facing b c a v d G H (o _ a e) (q _ v J)
  have w1 := facing c b v a (Ne.symm d) H G (q _ v J) (o _ a e)
  have L := sep _ a e w1 _ v J t1
  have R := (viewLaw a c.pos c.lane).trans (if_pos w1)
  have eq : seeAt i y = Y := by unfold Flow.rest at H;unfold seeAt at H R ⊢;bv_decide
  exact .inl (eq.symm ▸ c.st)

end
end MC.Cut.Strip.Fold
