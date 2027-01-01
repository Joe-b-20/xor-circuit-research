import RelayLow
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
theorem cleanClaim (p : Valid F) (a : r = 0 ∨ r = 3)
    (m : g ∈ F) (u : i ∈ usesAt F g) (k : block i ≠ r)
    (c : ¬crosses F (block i)) : ¬claim r (val g) := by
  obtain ⟨_,t,d,_,_,h⟩ := windowPair a
  have s := (List.mem_filter.mp u).1
  have y := withinBlock p s c (tailVal (List.mem_map_of_mem m)) (nonstage u) (used u)
  have l := Flow.overlap t s (by rw [d];exact Ne.symm k) y
  have v := h _ s k
  have z : val g &&& stripe r = 0 := by unfold seeAt at y;bv_decide
  simp [claim,z,l]

theorem payUnit (p : Valid F) (a : r = 0 ∨ r = 3) (f : affected F = [r]) (m : g ∈ F) :
    weightAt F g + (claim r (val g)).toNat ≤ 1 + (privateAt F r g).toNat +
      (privateAt F (r+1) g).toNat + (Joint.used (stage F) r g).toNat := by
  by_cases n : val g ∈ stage F
  · have z : usesAt F g = [] := by
      apply List.filter_eq_nil_iff.mpr;intro j s v;exact nonstage (F:=F) (g:=g) (i:=j) (List.mem_filter.mpr ⟨s,v⟩) n
    have t : singleLane (seeAt (r+1) (val g)) := by
      by_cases h : seeAt (r+1) (val g) = 0
      · rw [h];decide
      have e := (stageInfo p.fr).2.2.1 _ n
      rw [Lens.intact (windowPair a).2.1 e h]
      apply List.all_eq_true.mpr
      intro i s
      by_cases k : nib i (val g) = 0
      · simp [k]
      exact Bool.or_eq_true_iff.mpr (.inr (beq_iff_eq.mpr (e _ s k)))
    simp [weightAt,retained,n,z,claim,t,Joint.used];omega
  let A := (usesAt F g).filter fun i => decide (¬crosses F (block i))
  let D := (usesAt F g).filter fun i => decide (crosses F (block i))
  have h : A.length + D.length = (usesAt F g).length := by
    unfold A D;generalize usesAt F g = L
    induction L with
    | nil => rfl
    | cons i L ih => by_cases k : crosses F (block i) <;> simp [k] at ih ⊢ <;> omega
  have atMost : A.length + (claim r (val g)).toNat ≤ 1 := by
    by_cases v : claim r (val g)
    · have z : A = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i u b
        have c : ¬crosses F (block i) := of_decide_eq_true b
        have ne : block i ≠ r := by
          intro y;apply c;have b : block i ∈ affected F := by simp [f,y]
          exact of_decide_eq_true (List.mem_filter.mp b).2
        exact cleanClaim p a m u ne c v
      simp [z,v]
    simpa [v,A] using Lens.atMostOne p m
  have sub : D ⊆ [r,r+1].filter (fun i => privateAt F i g) := by
    intro i u
    obtain ⟨v,y⟩ := List.mem_filter.mp u
    obtain ⟨s,w⟩ := List.mem_filter.mp v
    have e : block i ∈ affected F := List.mem_filter.mpr ⟨blockMem s,y⟩
    rw [f,List.mem_singleton] at e
    have law : ∀ r ∈ [0,3], ∀ i ∈ positions, block i = r → i ∈ [r,r+1] := by decide
    exact List.mem_filter.mpr ⟨law _ (by simpa using a) _ s e,w⟩
  have t := subLen ((((show positions.Nodup by decide).filter _).filter _)) sub
  have l : D.length ≤ (privateAt F r g).toNat + (privateAt F (r+1) g).toNat := by
    change D.length ≤ _ at t
    cases u : privateAt F r g <;> cases b : privateAt F (r+1) g <;> simpa [u,b] using t
  rw [weightAt,retained,if_neg n];omega

theorem paidReserve (p : Valid F) (a : r = 0 ∨ r = 3) (f : affected F = [r]) :
    routedCost F + budgetPair F r ≤ F.length + Routes.size F r + Routes.size F (r+1) + Joint.paid F r := by
  have lemma1 (G : List Gate) (v : G ⊆ F) :
      (G.map (weightAt F)).sum + budgetPair G r ≤ G.length +
        (G.filter (privateAt F r)).length + (G.filter (privateAt F (r+1))).length +
        (G.filter (Joint.used (stage F) r)).length := by
    induction G with
    | nil => simp [budgetPair]
    | cons g G ih =>
      obtain ⟨m,h⟩ := List.cons_subset.mp v
      have val1 := payUnit p a f m
      have n := ih h
      simp only [List.map_cons,List.sum_cons,List.length_cons,budgetPair,List.filter_cons] at n ⊢
      cases o : claim r (val g) <;> cases u : privateAt F r g <;>
        cases b : privateAt F (r+1) g <;> cases c : Joint.used (stage F) r g <;>
        simp [o,u,b,c] at val1 ⊢ <;> omega
  have v := lemma1 F (List.Subset.refl _)
  rw [Routes.recount] at v;exact v

end
end MC.Cut.Strip.Fold
