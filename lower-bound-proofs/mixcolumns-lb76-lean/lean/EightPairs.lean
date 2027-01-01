import ForestCertificate
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh
variable {e : Mask}
def paired (F : List Gate) (a : Nib) : Prop := ∃ x ∈ wires F, ∃ y ∈ wires F,
    act x ∧ act y ∧ nib 0 x = nib 0 y ∧ nib 3 x = nib 3 y ∧ nib 7 x ^^^ nib 7 y = a

def trNib (a h : Nib) (s : Bool) : Bool :=
  if decide (a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8) then
    h &&& a != 0 && (s || decide (h ≠ a))
  else !s && decide (h = a)
def trouble (a : Nib) (x : Mask) := trNib a (nib 7 x) (act x)

theorem smallSignal : ∀ (a h k : Nib) (s t r : Bool),
    parity a → ¬ trNib a h s → ¬ trNib a k t → trNib a (h ^^^ k) r →
    (s = false → parity h = false → h = 0) →
    (t = false → parity k = false → k = 0) →
    (r = false → parity (h ^^^ k) = false → h ^^^ k = 0) →
    (s = false → r = t) → (t = false → r = s) →
    (s ∧ r ∧ t = false ∧ k = a) ∨ (t ∧ r ∧ s = false ∧ h = a) ∨ (s ∧ t ∧ r = false ∧ h ^^^ k = a) := by
  intro a h k s t r
  unfold parity trNib
  bv_decide


theorem detect (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    {a : Nib} (o : parity a) (m : x ∈ wires F) (u : trouble a x) : paired F a := by
  suffices trouble a x → paired F a from this u
  apply ancestors (P:=fun y => trouble a y → paired F a) p.ok.1 _ _ m
  · intro y v _ w
    have test : inputs.all (fun z => decide (∀ a : Nib, parity a → trouble a z = false)) := by native_decide
    have ti : ∀ a : Nib, parity a → trouble a y = false := of_decide_eq_true (List.all_eq_true.mp test _ v)
    have t := ti a o
    simp [t] at w
  intro g v l r b
  by_cases c : trouble a g.1
  · exact l c
  by_cases e : trouble a g.2
  · exact r e
  obtain ⟨v₁,v₂⟩ := Flow.parents p v
  have h := noEven p d v₁
  have i := noEven p d v₂
  have j := noEven p d (x:=val g) (List.mem_append.mpr (.inl (List.mem_map_of_mem v)))
  have vg : val g ∈ wires F := List.mem_append.mpr (.inl (List.mem_map_of_mem v))
  have w := smallSignal a (nib 7 g.1) (nib 7 g.2) (act g.1) (act g.2) (act (val g))
    o c e (by rw [←nibXor];exact b) h i (by rw [←nibXor];exact j)
    (by unfold act stripe val;bv_decide) (by unfold act stripe val;bv_decide)
  rcases w with ⟨s,t,q,rfl⟩|⟨s,t,q,rfl⟩|⟨s,t,q,rfl⟩
  · refine ⟨_,v₁,_,vg,s,t,?_⟩
    unfold act stripe at q
    unfold val nib
    bv_decide
  · refine ⟨_,v₂,_,vg,s,t,?_⟩
    unfold act stripe at q
    unfold val nib
    bv_decide
  · refine ⟨_,v₁,_,v₂,s,t,?_⟩
    unfold val act stripe at q
    unfold nib
    bv_decide
theorem eightPairs (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (a : Nib) (o : parity a) : paired F a := by
  have test : ∀ a : Nib, parity a → outputs.any (trouble a) := by native_decide
  obtain ⟨z,m,w⟩ := List.any_eq_true.mp (test a o)
  exact detect p d o (p.ok.2 _ m) w
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
