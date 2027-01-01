import StrikePure
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Strike
open MC.Innovations (sums)
variable {V : Mask → Prop} {f : Mask → Mask} {D W I : Word}
open Spill
variable {a b c : Gate} {M : Mask}

def externalDebts (F : List Gate) (B : Nat → Bool) (M : Mask) (a : Gate) (H : List Gate) :=
  (Spill.surplus F B M H).filter (fun g => !paired F B a g)

/-- The same independent set bounds both the translated matches and
    incident altered equations. A surplus label available for one cannot
    pay the other. -/
theorem account (p : Least F) (w : Window B M) (u : a ∈ carriers F B M)
    (m : Match F B (val a) L)
    (k : a ∈ H) (b : (sums (H.map (ext M))).Nodup) :
    L.length ≤ (externalDebts F B M a H).length + (purePorts F B M).length := by
  let V := fun y : Mask => y &&& ~~~M ∈ sums (without M H a)
  have z : V 0 := by
    unfold V;rw [show (0 : Mask) &&& ~~~M = 0 by bv_decide]
    exact Innovations.zero _
  have plus {x y : Mask} (i : V x) (j : V y) : V (x ^^^ y) := by
    unfold V;rw [show (x ^^^ y) &&& ~~~M = (x &&& ~~~M) ^^^ (y &&& ~~~M) by bv_decide]
    exact Innovations.add i j
  have inside (x : Mask) (h : x &&& M = x) : V x := by
    unfold V;rw [show x &&& ~~~M = 0 by bv_decide];exact Innovations.zero _
  have freeA := freePeer (mx u).1 (mx u).2.1
  have n : ¬V (val a) := absentLabel b k
  let D := (externalDebts F B M a H).map val ++ purePorts F B M
  suffices l : L.length ≤ D.length from by simpa [D] using l
  apply robust ⟨p.valid.ok,p.shortest⟩ z (fun i j => plus i j)
    (fun _ t => inside _ (w.outputs _ t)) freeA m n
  intro y t d q
  apply List.mem_append.mpr
  by_cases e : y &&& M = 0
  · exact .inr (pureMem.mpr ⟨t,e⟩)
  have v : y &&& M ≠ y := fun r => q (inside y r)
  have j : y ∉ 0 :: stage F := fun h => v ((stageProject p.valid w h).resolve_left e)
  obtain ⟨g,r,rfl,c⟩ := sharedSource p B y t.1 t.2 j
  have ne : g ≠ a := by
    intro h;subst g;exact d (by simp [free])
  have ex : g ∉ H := fun t => q (otherLabel t ne)
  exact .inl (List.mem_map_of_mem (List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨mix r c e v,decide_eq_true ex⟩,by simp [paired,d]⟩))

theorem localBudget (p : Least F) (w : Window B M) (u : a ∈ carriers F B M)
    (m : Match F B (val a) L)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((carriers F B M).map (ext M))) :
    I.length + L.length + (touching F B M a).length ≤
      (carriers F B M).length + (purePorts F B M).length := by
  obtain ⟨H,k,b,r⟩ := budget u nd s
  have j := account p w u m k b
  have i := incidence p.valid w u k b
  have t := (List.filter_append_perm (paired F B a) (Spill.surplus F B M H)).length_eq
  rw [List.length_append] at t
  unfold externalDebts at j
  omega

theorem readerBudget (p : Least F) (w : Window B M) (u : a ∈ carriers F B M)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((carriers F B M).map (ext M))) :
    I.length + (Spill.readers F B (val a)).length + (touching F B M a).length ≤
      (carriers F B M).length + (purePorts F B M).length ∧
    (purePorts F B M).length ≤ (erased F B M).length :=
  ⟨localBudget p w u (readerMatch ⟨p.valid.ok,p.shortest⟩ B (val a)) nd s,pureBudget p w⟩

end Strike
end
end MC.Cut.Strip.Fold.Triad.Core
