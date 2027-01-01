import RelayDistrict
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
def Across (F : List Gate) (x : Mask) :=
  ∃ i ∈ positions, ∃ j ∈ positions, usedAt F i x ∧ usedAt F j x ∧ block i ≠ block j
def Active (F : List Gate) (ρ : Mask → Mask) (x : Mask) (i : Nat) :=
  i ∈ positions ∧ usedAt F i x ∧ (Across F x → seeAt i (ρ x) = ρ x)
def Aligned (F : List Gate) (ρ : Mask → Mask) :=
  ∀ x ∈ wires F, x ∉ stage F → ∀ i ∈ positions, ∀ j ∈ positions, usedAt F i x →
    usedAt F j x → block i = block j → seeAt i (ρ x) = seeAt j (ρ x)
def Border (F : List Gate) (ρ : Mask → Mask) (P : Bundle.Plan) :=
  ∀ g ∈ F, val g ∉ stage F → ∀ i, Active F ρ (val g) i →
    ∀ x, x = g.1 ∨ x = g.2 → x ∉ stage F → Across F x → seeAt i (ρ x) ≠ ρ x →
    seeAt i (ρ x) ∈ top P
structure Held (F : List Gate) (ρ : Mask → Mask) (P : Bundle.Plan) (x : Mask) : Prop where
  get : ∀ i, Active F ρ x i → seeAt i (ρ x) ∈ Bundle.stock P i
  both : ∀ i j, Active F ρ x i → Active F ρ x j → block i ≠ block j → ρ x ∈ top P

theorem topView (b : Build H P) (s : i ∈ positions) (h : x ∈ top P) : seeAt i x ∈ top P := by
  by_cases k : seeAt i x = 0
  · rw [k];exact List.mem_cons_self
  have m := (List.mem_cons.mp h).resolve_left (fun z => k (by simp [z,seeAt]))
  rwa [Lens.intact s ((stageInfo b.fr).2.2.1 _ m) k]

theorem heldTop (b : Build H P) (h : ρ x ∈ top P) : Held F ρ P x :=
  ⟨fun _ u => here _ _ (topView b u.1 h),fun _ _ _ _ _ => h⟩
theorem Held.grow (h : Held F ρ P x) (k : Extends P Q) : Held F ρ Q x :=
  ⟨fun _ u => k.store _ (h.get _ u),fun _ _ a d n => k.base (h.both _ _ a d n)⟩

theorem firstActive (m : ∃ i, Active F ρ x i)
    (k : ∀ i j, Active F ρ x i → Active F ρ x j → block i = block j) :
    ∃ i, Active F ρ x i ∧ ∀ j, Active F ρ x j → i = j ∨ dropHigh j ∧ i = j-1 := by
  obtain ⟨i,u⟩ := m
  by_cases a : dropHigh i ∧ Active F ρ x (i-1)
  · obtain ⟨n,v⟩ := prevPlain a.1
    refine ⟨i-1,a.2,?_⟩
    intro j w
    by_cases e : i-1 = j
    · exact .inl e
    exact .inr ((sameBlock v w.1 e (k _ _ a.2 w)).resolve_right fun h => n h.1)
  refine ⟨i,u,?_⟩
  intro j w
  by_cases e : i = j
  · exact .inl e
  exact .inr ((sameBlock u.1 w.1 e (k _ _ u w)).resolve_right fun h => a ⟨h.1,h.2 ▸ w⟩)

structure Arm (F : List Gate) (ρ : Mask → Mask) (P : Bundle.Plan) (z x : Mask) : Prop where
  localAt : ∀ i, Active F ρ z i → seeAt i (ρ x) ∈ Bundle.stock P i
  hidden : ∀ i, Active F ρ z i → Across F z → seeAt i (ρ x) ≠ ρ x → seeAt i (ρ x) ∈ top P
  shared : ∀ i j, Active F ρ z i → Active F ρ z j → block i ≠ block j →
    seeAt i (ρ x) = ρ x → seeAt j (ρ x) = ρ x → ρ x ∈ top P

theorem armOf (p : Valid F) (b : Build H P) (a : Images F P ρ) (e : Border F ρ P)
    (m : g ∈ F) (n : val g ∉ stage F) (l : x = g.1 ∨ x = g.2) (h : Held F ρ P x) :
    Arm F ρ P (val g) x := by
  have sub (i) (s : i ∈ positions) (u : usedAt F i (val g)) : usedAt F i x := by
    obtain ⟨v,w⟩ := p.closed _ m _ s u
    rcases l with rfl|rfl <;> assumption
  have endAt (i) (u : Active F ρ (val g) i) (d : Across F x) (k : seeAt i (ρ x) ≠ ρ x) :
      seeAt i (ρ x) ∈ top P := by
    by_cases y : x ∈ stage F
    · exact topView b u.1 (a _ y)
    exact e _ m n _ u _ l y d k
  refine ⟨?_,?_,fun _ _ u v j y z => h.both _ _
    ⟨u.1,sub _ u.1 u.2.1,fun _ => y⟩ ⟨v.1,sub _ v.1 v.2.1,fun _ => z⟩ j⟩
  · intro i u
    by_cases k : Across F x ∧ seeAt i (ρ x) ≠ ρ x
    · exact here _ _ (endAt _ u k.1 k.2)
    exact h.get _ ⟨u.1,sub _ u.1 u.2.1,fun d => Classical.byContradiction fun y => k ⟨d,y⟩⟩
  rintro i u ⟨j,s,k,v,y,z,c⟩
  exact endAt _ u ⟨j,s,k,v,sub j s y,sub k v z,c⟩

end
end MC.Cut.Strip.Fold
