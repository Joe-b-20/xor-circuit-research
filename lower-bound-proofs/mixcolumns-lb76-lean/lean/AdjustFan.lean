import ParityFan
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

open TwoHoles (axes in12 sumsContains)
open MC.Innovations (sums)
variable {K u : Mask}

def adjust12 (u x : Mask) :=
  if odd2 x then cut12 x ^^^ cut12 u else cut12 x

theorem adjustAdd (u x y : Mask) :
    adjust12 u (x ^^^ y) = adjust12 u x ^^^ adjust12 u y := by
  unfold adjust12
  rw [odd2Xor]
  unfold cut12
  cases odd2 x <;> cases odd2 y <;> simp <;> bv_decide

private theorem adjustSource {A : Word} (wf : wellFormed F)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K)
    (ev : ∀ g ∈ F.filter evenHot, cut12 (val g) ∈ sums A)
    (od : ∀ x ∈ (keyReads F K).filter odd2, adjust12 u x ∈ sums A)
    (m : x ∈ wires F) (q : ¬quiet x) (e : odd2 x = false ∨ key x ≠ K) :
    adjust12 u x ∈ sums A := by
  let P (x : Mask) := ¬quiet x → (odd2 x = false ∨ key x ≠ K) → adjust12 u x ∈ sums A
  suffices P x from this q e
  apply ancestors (P := P) wf _ _ m
  · intro y j _ n _
    have tab : inputs.all (fun x => quiet x || (!odd2 x && cut12 x == 0)) := by native_decide
    have d := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp tab _ j)).resolve_left n
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp d
    rw [adjust12,if_neg (by simpa using a),beq_iff_eq.mp c]
    exact Innovations.zero _
  intro g j l r v w
  by_cases b : incoming g
  · by_cases d : edge g &&& in12 = 0
    · obtain ⟨a,b',c⟩ := edgeData b
      have ih : P (tail g) := by unfold tail;split <;> assumption
      have t : cut12 (val g) = cut12 (tail g) := by
        rw [←b'] at d
        unfold cut12
        bv_decide
      have o : odd2 (val g) = odd2 (tail g) := by
        rw [←odd2Cut (val g),t,odd2Cut]
      rw [o,a] at w
      rw [adjust12,o,t]
      exact ih c w
    have ee := w.resolve_right (fun n => n (h _ (List.mem_filter.mpr ⟨j,b⟩) d))
    have t : g ∈ F.filter evenHot :=
      List.mem_filter.mpr ⟨j,Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨b,bne_iff_ne.mpr d⟩,by simp [ee]⟩⟩
    rw [adjust12,if_neg (by simp [ee])]
    exact ev _ t
  have v1 : ¬quiet g.1 := by intro t;exact b (by simp [incoming,v,t])
  have v2 : ¬quiet g.2 := by intro t;exact b (by simp [incoming,v,t])
  have ch : charged g := by simp [charged,v,b]
  have usePort (w : readsK K g) : portK K g ∈ keyReads F K :=
    List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨j,w⟩))
  rw [val,adjustAdd]
  apply Innovations.add
  · by_cases f : key g.1 = K
    · have a := usePort (by simp [readsK,ch,f])
      rw [portK,if_pos f] at a
      by_cases y : odd2 g.1
      · exact od _ (List.mem_filter.mpr ⟨a,y⟩)
      exact l v1 (.inl (by simpa using y))
    exact l v1 (.inr f)
  by_cases f : key g.2 = K
  · have a := usePort (by simp [readsK,ch,f])
    have d : key g.1 ≠ K := by
      intro n
      apply v
      apply (keyZero _).mpr
      rw [val,keyAdd,n,f,BitVec.xor_self]
      rfl
    rw [portK,if_neg d] at a
    by_cases y : odd2 g.2
    · exact od _ (List.mem_filter.mpr ⟨a,y⟩)
    exact r v2 (.inl (by simpa using y))
  exact r v2 (.inr f)

private def evenChoice := primary (col 1) ++ (primary (col 3)).take 3

theorem adjustRank {A : Word} (p : Computes F)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K)
    (ev : ∀ g ∈ F.filter evenHot, cut12 (val g) ∈ sums A)
    (od : ∀ x ∈ (keyReads F K).filter odd2, adjust12 u x ∈ sums A) :
    7 ≤ A.length := by
  have tab : evenChoice.length = 7 ∧ evenChoice ⊆ outputs ∧
      evenChoice.all (fun x => !quiet x && !odd2 x) = true ∧
      (sums (evenChoice.map cut12)).Nodup := by native_decide
  obtain ⟨n,t,q,nd⟩ := tab
  have incl : sums (evenChoice.map cut12) ⊆ sums A := by
    apply Innovations.included
    intro y j
    obtain ⟨x,b,rfl⟩ := List.mem_map.mp j
    obtain ⟨a,e⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp q x b)
    have f := adjustSource p.1 h ev od (p.2 _ (t b)) (by simpa using a) (.inl (by simpa using e))
    rwa [adjust12,if_neg (by simpa using e)] at f
  have bound := Sharing.length_le nd (fun _ m => incl m)
  rw [Innovations.sumsize, Innovations.sumsize, List.length_map, n] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

/-- The first odd read can be absorbed by translating every odd payload.
Only subsequent odd reads contribute to the seven even target dimensions. -/
theorem adjustedSeven (p : Computes F)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K) :
    7 ≤ (F.filter evenHot).length + (((keyReads F K).filter odd2).length - 1) := by
  let O := (keyReads F K).filter odd2
  let u := O.headD 0
  let A := (F.filter evenHot).map (fun g => cut12 (val g)) ++ O.tail.map (adjust12 u)
  have m : 7 ≤ A.length := by
    apply adjustRank (u:=u) p h
    · intro g j
      exact sumsContains (List.mem_append_left _ (List.mem_map_of_mem (f:=fun g => cut12 (val g)) j))
    intro y n
    have nz : y = u ∨ y ∈ O.tail := by
      change y ∈ O at n
      unfold u
      revert n
      cases O with
      | nil => simp
      | cons x l => exact List.mem_cons.mp
    rcases nz with e|q
    · have b := (List.mem_filter.mp n).2
      rw [adjust12,if_pos b,e,BitVec.xor_self]
      exact Innovations.zero _
    exact sumsContains (List.mem_append_right _ (List.mem_map_of_mem q))
  rw [show A.length = _ from List.length_append, List.length_map, List.length_map, List.length_tail] at m
  exact m
end MC.Cut.Strip.Fold.Triad.Exterior
