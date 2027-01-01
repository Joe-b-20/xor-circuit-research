import CrossingCertificate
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
open Triple (act)
open MC.Dual
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical
open TwoGap TwoGap.Shear
open Seventh (highOnly)
noncomputable section

theorem oddKey (y : Mask) : odd (key y) = odd y := by
  unfold odd key nib stripe;bv_decide

/-- Only charged values need a parity test. Every other visible wire
    has a root among those values or among the inputs. -/
theorem evenFromCharged (p : Computes F)
    (h : ∀ g ∈ F.filter charged, act (val g) → odd (val g) = false)
    (x : Mask) (m : x ∈ wires F) (a : act x) : odd x = false := by
  obtain ⟨y,v,e⟩ := List.mem_map.mp (rootOfVisible p m (by simp [Triple.quiet,a]))
  have t : act y := by rw [←actKey,e,actKey];exact a
  rw [←oddKey,←e,oddKey]
  rcases List.mem_append.mp v with u|u
  · obtain ⟨g,k,rfl⟩ := List.mem_map.mp u
    exact h _ k t
  have test : inputs.all fun z => decide (act z → odd z = false) := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp test y (List.mem_filter.mp u).1) t

theorem evenRank (p : Valid F) (even : ∀ x ∈ wires F, act x → odd x = false) :
    3 ≤ (Shear.evens F).length := by
  have span (x : Mask) (m : x ∈ wires F) (t : act x) : nib 7 x ∈ nibSums (Shear.evens F) := by
    revert t
    apply ancestors (P:=fun z => act z → nib 7 z ∈ nibSums (Shear.evens F)) p.ok.1 _ _ m
    · intro y v _ u
      have test : inputs.all fun a => decide (act a → nib 7 a = 0) := by native_decide
      have e := (of_decide_eq_true ((List.all_eq_true.mp test) y v)) u
      rw [e];exact nibZero _
    intro g v l r u
    have a := (Flow.parents p v).1
    have b := (Flow.parents p v).2
    have c := even (val g) (List.mem_append.mpr (.inl (List.mem_map_of_mem v))) u
    have e : act g.1 ∨ act g.2 := by
      simp only [act,stripe,bne_iff_ne,val] at u ⊢
      bv_decide
    have d : odd g.1 = odd g.2 := by
      unfold odd Shear.parity nib val at c
      unfold odd Shear.parity nib
      bv_decide
    rw [val,nibXor]
    apply nibAdd
    · by_cases k : act g.1
      · exact l k
      · exact Shear.known p a (by simpa using k) (d.trans (even _ b (e.resolve_left k)))
    · by_cases k : act g.2
      · exact r k
      · exact Shear.known p b (by simpa using k) (d.symm.trans (even _ a (e.resolve_right k)))
  have inc : ([3,6,12] : List Nib) ⊆ nibSums (Shear.evens F) := by
    intro y j
    let T : List Mask := [row 0,row 8,row 16]
    have t : [3,6,12] ⊆ T.map (nib 7) := by unfold T;native_decide
    have test : T.all fun y => decide (y ∈ outputs ∧ act y) := by unfold T;native_decide
    obtain ⟨z,e,rfl⟩ := List.mem_map.mp (t j)
    obtain ⟨a,b⟩ := of_decide_eq_true (List.all_eq_true.mp test _ e)
    exact span _ (p.ok.2 _ a) b
  have h := subLen (by decide : (nibSums [3,6,12]).Nodup) (nibClosure inc)
  rw [nibSize,nibSize,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h
  exact h

theorem evenCharge (p : Valid F)
    (h : ∀ g ∈ F.filter charged, act (val g) → odd (val g) = false) :
    33 ≤ (F.filter charged).length := by
  rw [split_charge]
  have := joint26 p
  have := Shear.extra p
  have := evenRank p (evenFromCharged p.ok h)
  omega

#print axioms evenCharge
end
end MC.Cut.Strip.Fold.Triad.Exterior
