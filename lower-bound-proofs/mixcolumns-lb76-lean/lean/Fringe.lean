import StripRoute
import Contact
import Innovations

namespace MC.Fringe

open Innovations
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {F : List Gate} {A B C : Mask} {T L : List Mask}

def key (B x : Mask) := x &&& B

/-- The gates missing A and touching B. -/
def marked (A B : Mask) (g : Gate) : Bool :=
  decide (val g &&& A = 0 ∧ val g &&& B ≠ 0)

/-- New directions can arrive here from a parent missing both A and B.
    Such an arrival repeats a previous B projection. -/
def entering (A B : Mask) (g : Gate) : Bool :=
  marked A B g && decide (g.1 &&& A = 0 ∧ g.2 &&& A = 0 ∧ (g.1 &&& B = 0 ∨ g.2 &&& B = 0))

private def fixed (A B : Mask) (g : Gate) := marked A B g && !(entering A B g)

private theorem first {x : Mask} (wf : wellFormed F) (m : x ∈ wires F)
    (a : x &&& A = 0) (b : x &&& B ≠ 0) (n : x &&& B ∉ inputs.map (key B)) :
    x &&& B ∈ (F.filter (fixed A B)).map (fun g => val g &&& B) := by
  induction F generalizing x with
  | nil => exact False.elim (n (List.mem_map.mpr ⟨x,m,rfl⟩))
  | cons g G ih =>
    obtain ⟨⟨i,j⟩,w⟩ := wf_cons.mp wf
    have sub (z : Mask) (r : z ∈ (G.filter (fixed A B)).map (fun f => val f &&& B)) :
        z ∈ ((g::G).filter (fixed A B)).map (fun f => val f &&& B) := by
      rw [List.filter_cons];split
      · exact List.mem_cons_of_mem _ r
      exact r
    rcases List.mem_cons.mp m with rfl|s
    · by_cases e : entering A B g
      · obtain ⟨u,v,h⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp e).2
        rcases h with l|r
        · rw [show val g &&& B = g.2 &&& B by unfold val; bv_decide] at b n ⊢
          exact sub _ (ih w j v b n)
        rw [show val g &&& B = g.1 &&& B by unfold val; bv_decide] at b n ⊢
        exact sub _ (ih w i u b n)
      have d : fixed A B g := Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨a,b⟩, by simpa using e⟩
      exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨List.mem_cons_self,d⟩,rfl⟩
    exact sub _ (ih w s a b n)

private theorem length_le {xs ys : List Mask} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp nd
    have hx := sub List.mem_cons_self
    have he := ih (ys := ys.erase x) nd (by
      intro y hy
      have ne : y ≠ x := fun e => nx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem x hy)))
    rw [List.length_erase_of_mem hx] at he
    have pos := List.length_pos_of_mem hx
    rw [List.length_cons]
    omega

private theorem partition (F : List Gate) (A B : Mask) :
    (F.filter (fixed A B)).length + (F.filter (entering A B)).length =
      (F.filter (marked A B)).length := by
  induction F with
  | nil => rfl
  | cons g G ih =>
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    have u : entering A B g → marked A B g := fun e => (Bool.and_eq_true_iff.mp e).1
    unfold fixed at *
    cases a : marked A B g <;> cases b : entering A B g <;> simp [a,b] at u ⊢ <;> omega

/-- Each distinct required B value missing among inputs needs a separate
    marked gate in addition to all entries. -/
theorem count (ok : Computes F) (sub : T ⊆ outputs) (nd : (T.map (key B)).Nodup)
    (h : ∀ x ∈ T, x &&& A = 0 ∧ x &&& B ≠ 0 ∧ x &&& B ∉ inputs.map (key B)) :
    T.length + (F.filter (entering A B)).length ≤ (F.filter (marked A B)).length := by
  have inc : T.map (key B) ⊆ (F.filter (fixed A B)).map (fun g => val g &&& B) := by
    intro t m
    obtain ⟨x,s,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,b,n⟩ := h _ s
    exact first ok.1 (ok.2 x (sub s)) a b n
  have w := length_le nd inc
  rw [List.length_map,List.length_map] at w
  have := partition F A B
  omega

private theorem generator {x : Mask} (h : x ∈ L) : x ∈ sums L := by
  induction L with
  | nil => simp at h
  | cons a as ih =>
    apply List.mem_append.mpr
    rcases List.mem_cons.mp h with rfl | m
    · exact .inr (List.mem_map.mpr ⟨0,zero as,BitVec.xor_zero⟩)
    · exact .inl (ih m)

/-- A pair of A-active parents can cancel A, but the resulting C direction
    is still in the old span. A pair with both B projections nonzero simply
    propagates the induction hypothesis. -/
theorem span (ok : Computes F) (init : ∀ x ∈ inputs, x &&& B ≠ 0 → x &&& C = 0)
    (prior : ∀ x ∈ wires F, x &&& A ≠ 0 → x &&& C ∈ sums L) :
    ∀ x ∈ wires F, x &&& A = 0 → x &&& B ≠ 0 →
      x &&& C ∈ sums (L ++ (F.filter (entering A B)).map (fun g => val g &&& C)) := by
  let J := L ++ (F.filter (entering A B)).map (fun g => val g &&& C)
  have old : sums L ⊆ sums J := included (fun _ m => generator (List.mem_append_left _ m))
  suffices ∀ G : List Gate, G ⊆ F → wellFormed G → ∀ x ∈ wires G, x &&& A = 0 →
      x &&& B ≠ 0 → x &&& C ∈ sums J from this F (List.Subset.refl _) ok.1
  intro G
  induction G with
  | nil =>
    intro _ _ x m _ b
    rw [init _ m b]
    exact zero J
  | cons g G ih =>
    intro s wf x m a b
    obtain ⟨mg,d⟩ := List.cons_subset.mp s
    obtain ⟨⟨i,j⟩,w⟩ := wf_cons.mp wf
    rcases List.mem_cons.mp m with rfl|t
    · have addEq : val g &&& C = (g.1 &&& C) ^^^ (g.2 &&& C) := by unfold val;bv_decide
      by_cases q : g.1 &&& A = 0
      · have r : g.2 &&& A = 0 := by unfold val at a; bv_decide
        by_cases z : g.1 &&& B = 0 ∨ g.2 &&& B = 0
        · have e : entering A B g :=
            Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨a,b⟩,decide_eq_true ⟨q,r,z⟩⟩
          exact generator (List.mem_append_right L (List.mem_map.mpr
            ⟨g,List.mem_filter.mpr ⟨mg,e⟩,rfl⟩))
        rw [addEq]
        exact add (ih d w _ i q (not_or.mp z).1) (ih d w _ j r (not_or.mp z).2)
      have r : g.2 &&& A ≠ 0 := by unfold val at a; bv_decide
      have sub : wires G ⊆ wires F := by
        intro y h
        apply List.mem_append.mpr
        rcases List.mem_append.mp h with k|k
        · obtain ⟨f,u,rfl⟩ := List.mem_map.mp k
          exact .inl (List.mem_map_of_mem (d u))
        exact .inr k
      rw [addEq]
      exact old (add (prior _ (sub i) q) (prior _ (sub j) r))
    exact ih d w _ t a b

end MC.Fringe
