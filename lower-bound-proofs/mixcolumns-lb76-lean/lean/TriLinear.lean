import TriRepair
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

structure Lin (ρ : Mask → Mask) : Prop where
  linear : ∀ x y, ρ (x ^^^ y) = ρ x ^^^ ρ y
  comm : ∀ i ∈ positions, ∀ x, seeAt i (ρ x) = ρ (seeAt i x)

theorem Lin.zero (l : Lin ρ) : ρ 0 = 0 := by have h := l.linear 0 0;bv_decide

theorem Lin.merge (l : Lin ρ) (d : Lin τ) : Lin (plus ρ τ) := by
  constructor
  · intro x y;unfold plus;rw [l.linear,d.linear];bv_decide
  intro i s x;unfold plus;rw [← l.comm _ s,← d.comm _ s];unfold seeAt;bv_decide

theorem other (s : t ∈ positions) (a : i ∈ positions) (d : t ≠ i) (k : localTo i x) :
    nib t x = 0 := by
  have n := stripeApart s a d
  apply vanish s;unfold localTo at k;bv_decide

theorem noDot (f : Nib) : dot f 0 = false :=
  (show ∀ f : Nib, dot f 0 = false by decide) f

theorem off (v : nib t x = 0) : project t T f x = x := by unfold project;rw [v,noDot];rfl

theorem linearProj (s : t ∈ positions) (l : localTo t T) (f : Nib) : Lin (project t T f) := by
  refine ⟨add t T f,?_⟩
  intro i a x
  have q := viewLaw a s l
  by_cases h : Portals.view i t
  · rw [if_pos h] at q
    have z : nib t (x ^^^ seeAt i x) = 0 := by
      have b := beq_iff_eq.mp h
      apply vanish s;unfold seeAt;bv_decide
    rw [nibXor] at z
    have e : nib t (seeAt i x) = nib t x := by bv_decide
    unfold project;rw [e];split
    · unfold seeAt at q ⊢;bv_decide
    rfl
  rw [if_neg h] at q
  have b := (show ∀ i ∈ positions, ∀ t ∈ positions,
    ¬Portals.view i t → Lens.window i &&& stripe t = 0 by native_decide) _ a _ s h
  have z : nib t (seeAt i x) = 0 := by apply vanish s;unfold seeAt;bv_decide
  rw [off z];unfold project;split
  · unfold seeAt at q ⊢;bv_decide
  rfl

theorem Lin.fit (l : Lin ρ) (p : Valid F)
    (a : ∀ b ∈ arrivals F r, ρ (Portals.signal F b) = 0) (s : i ∈ positions)
    (e : block i = r) (m : x ∈ wires F) (n : x ∉ stage F) (u : usedAt F i x) :
    seeAt i (ρ x) = ρ x := by
  have D : Space (fun y => ρ y = 0) :=
    ⟨l.zero,fun {x y} hx hy => by rw [l.linear,hx,hy];rfl⟩
  have v : ρ (Flow.rest i x) = 0 := Portals.span p D a _ s e _ m u n
  unfold Flow.rest at v;rw [l.linear] at v
  rw [l.comm _ s];bv_decide

def Charge (F : List Gate) (n : Nat) :=
  ∃ R, Bundle.Valid R ∧ Bundle.totalCost R ≤ F.length + n

theorem account {c : Nat} (p : Valid F) (l : Lin ρ) (b : Build [] P) (u : Images F P ρ)
    (al : Aligned F ρ) (e : Border F ρ P) (d : Repair P ρ c)
    (h : Bundle.totalCost P + c ≤ kept F + N + (F.filter (freeMap F ρ)).length) : Charge F N := by
  obtain ⟨Q,f,inc,_,_,m,cost⟩ := relayRun p l.linear al e b u p.ok.1 (List.Subset.refl _)
  change Bundle.totalCost Q + (F.filter (freeMap F ρ)).length + kept F ≤
    Bundle.totalCost P + F.length at cost
  have y : Paid Q ρ := by
    intro i s x k
    have v := (l.comm i s x).trans (congrArg ρ (Lens.dest s k))
    rw [← v]
    exact (m _ (p.ok.2 _ (RankEdit.over i s k))).get i ⟨s,selected k,fun _ => v⟩
  obtain ⟨R,z,r⟩ := d Q f inc y
  exact ⟨R,z,by omega⟩

theorem closed {c : Nat} (p : Valid F) (l : Lin ρ) (b : Build [] P) (u : Images F P ρ)
    (d : Repair P ρ c) (z : ∀ j, ∀ a ∈ arrivals F j, ρ (Portals.signal F a) = 0)
    (h : Bundle.totalCost P + c ≤ kept F + N + (F.filter (freeMap F ρ)).length) : Charge F N := by
  refine account p l b u ?_ ?_ d h
  · intro x m n i s j t v w _
    exact (l.fit p (z _) s rfl m n v).trans (l.fit p (z _) t rfl m n w).symm
  intro g mg _ i a x e n _ ne
  obtain ⟨o,q⟩ := parents p mg
  obtain ⟨v,w⟩ := p.closed _ mg _ a.1 a.2.1
  exact (ne (l.fit p (z _) a.1 rfl (by rcases e with rfl|rfl <;> assumption) n
    (by rcases e with rfl|rfl <;> assumption))).elim

end Triad
end
end MC.Cut.Strip.Fold
