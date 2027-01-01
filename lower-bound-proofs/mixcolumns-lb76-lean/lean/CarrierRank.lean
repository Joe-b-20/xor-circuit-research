import SpillRank
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open MC.Innovations (sums)
variable {M : Mask} {I : Word}

/-- A carrier requiring both projected operands cannot introduce an
    independent exterior direction. -/
def twoInputs (M : Mask) (g : Gate) :=
  decide (g.1 &&& M ≠ 0 ∧ g.2 &&& M ≠ 0)

def entries (F : List Gate) (B : Nat → Bool) (M : Mask) :=
  (carriers F B M).filter fun g => !twoInputs M g

theorem spanEntries (p : Valid F) (w : Window B M) :
    sums ((carriers F B M).map (ext M)) ⊆ sums ((entries F B M).map (ext M)) := by
  let S := sums ((entries F B M).map (ext M))
  have zero : (0 : Mask) ∈ S := Innovations.zero _
  let D := fun x : Mask => reaches F B x → reaches F (complement B) x →
    x &&& M ≠ 0 → x &&& ~~~M ∈ S
  have stageZero (x : Mask) (s : x ∈ stage F) (u : x &&& M ≠ 0) : x &&& ~~~M = 0 := by
    have := (stageProject p w (List.mem_cons_of_mem _ s)).resolve_left u
    bv_decide
  have atRoot (x) (i : x ∈ inputs) : D x := by
    intro _ _ u
    rw [stageZero x ((stageInfo p.fr).1 i) u]
    exact zero
  have step (g) (m : g ∈ F) (l : D g.1) (r : D g.2) : D (val g) := by
    intro h k a
    by_cases z : val g &&& ~~~M = 0
    · rw [z];exact zero
    by_cases b : twoInputs M g
    · obtain ⟨x,y⟩ := of_decide_eq_true b
      have d := follow m h
      have e := follow m k
      have t := Innovations.add (l d.1 e.1 x) (r d.2 e.2 y)
      rw [show val g &&& ~~~M = (g.1 &&& ~~~M) ^^^ (g.2 &&& ~~~M) by unfold val;bv_decide]
      exact t
    have c : across F whole B g := acrossIff.mpr ⟨fun s => z (stageZero _ s a),h,k⟩
    have q : g ∈ entries F B M := List.mem_filter.mpr ⟨mix m c a
      (fun d => z (by bv_decide)), by simp [b]⟩
    exact MC.Reverse.memberSum (List.mem_map_of_mem (f:=ext M) q)
  apply Innovations.included
  intro x m
  obtain ⟨g,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨t,c,u,_⟩ := mx h
  have d := acrossIff.mp c
  have k : val g ∈ wires F := List.mem_append.mpr (.inl (List.mem_map_of_mem t))
  exact ancestors (P:=D) p.ok.1 (fun y i _ => atRoot y i) step k d.2.1 d.2.2 u

theorem rankAndPairs (p : Valid F) (w : Window B M)
    (nd : (sums I).Nodup)
    (s : I ⊆ sums ((carriers F B M).map (ext M))) :
    I.length + ((carriers F B M).filter
      (fun g => decide (g.1 &&& M ≠ 0 ∧ g.2 &&& M ≠ 0))).length ≤ (carriers F B M).length := by
  have h := subLen nd (Innovations.included (s.trans (spanEntries p w)))
  rw [Innovations.sumsize,Innovations.sumsize,Nat.pow_le_pow_iff_right (by decide : 1 < 2),
    entries,List.length_map] at h
  have split (L : List Gate) : (L.filter (fun g => !twoInputs M g)).length +
      (L.filter (twoInputs M)).length = L.length := by
    induction L with
    | nil => rfl
    | cons g L ih =>
      rw [List.filter_cons,List.filter_cons]
      cases k : twoInputs M g <;> simp <;> omega
  exact Nat.le_trans (Nat.add_le_add_right h _) (Nat.le_of_eq (split (carriers F B M)))

end Spill
#print axioms Spill.rankAndPairs
end
end MC.Cut.Strip.Fold.Triad.Core
