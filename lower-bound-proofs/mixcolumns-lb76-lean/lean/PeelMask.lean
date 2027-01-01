import First18
import ProjectionPairRank
import Fringe

namespace MC.Peel
open MC.Innovations MC.Reverse MC.Cut.Strip
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
variable {F : List Gate} {x A B C : Mask} {U T : List Mask}

def join (A : Mask) (g : Gate) := decide (val g &&& A ≠ 0 ∧ (g.1 &&& A = 0 ∨ g.2 &&& A = 0))
def active (A : Mask) (g : Gate) := val g &&& A != 0
def ext (A : Mask) (g : Gate) := val g &&& ~~~A
def outside (A x : Mask) := x &&& ~~~A

private theorem arrives (p : Computes F) (init : ∀ y ∈ inputs, y &&& A ≠ 0 → outside A y = 0)
    (m : x ∈ wires F) : x &&& A ≠ 0 → outside A x ∈ sums ((F.filter (join A)).map (ext A)) := by
  apply ancestors (P:=fun z => z &&& A ≠ 0 → outside A z ∈ sums ((F.filter (join A)).map (ext A)))
    p.1 _ _ m
  · intro y my _ ny;rw [init y my ny];exact zero _
  intro g mg l r n
  by_cases a : g.1 &&& A = 0 ∨ g.2 &&& A = 0
  · exact generator (List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨mg,decide_eq_true ⟨n,a⟩⟩,rfl⟩)
  rw [show outside A (val g) = outside A g.1 ^^^ outside A g.2 by unfold outside val; bv_decide]
  exact add (l (not_or.mp a).1) (r (not_or.mp a).2)

theorem partition (F : List Gate) (A B : Mask) :
    (F.filter (charged A)).length + (F.filter (join A)).length +
      (F.filter (Fringe.marked A B)).length = (F.filter (active (A ||| B))).length := by
  induction F with
  | nil => rfl
  | cons g F ih =>
    have h : val g &&& (A ||| B) ≠ 0 ↔ val g &&& A ≠ 0 ∨ val g &&& B ≠ 0 := by bv_decide
    simp only [List.filter_cons,charged,join,Fringe.marked,active,bne_iff_ne,decide_eq_true_eq,h]
    grind only [List.length_cons]

/-- These two sets of independent rows can be charged simultaneously.
    A wire that touches A can feed the second computation by cancellation.
    Its contribution to C is already in the span of the first entries. -/
theorem countTwo (p : Computes F)
    (init : ∀ y ∈ inputs, y &&& A ≠ 0 → outside A y = 0)
    (ac : A &&& C = 0)
    (bc : ∀ y ∈ inputs, y &&& B ≠ 0 → y &&& C = 0)
    (u : U ⊆ outputs) (touch : ∀ y ∈ U, y &&& A ≠ 0 ∧ y &&& C = 0)
    (ind : (sums (U.map (outside A))).Nodup)
    (t : T ⊆ outputs) (nd : (T.map (Fringe.key B)).Nodup)
    (later : ∀ y ∈ T, y &&& A = 0 ∧ y &&& B ≠ 0 ∧ y &&& B ∉ inputs.map (Fringe.key B))
    (high : (sums (T.map (projection C))).Nodup) :
    (F.filter (charged A)).length + U.length + T.length + T.length ≤
      (F.filter (active (A ||| B))).length := by
  let L := (F.filter (join A)).map (ext A)
  let H := (F.filter (Fringe.entering A B)).map (fun g => val g &&& C)
  have prior (y) (m : y ∈ wires F) (a : y &&& A ≠ 0) : y &&& C ∈ sums (L.map (projection C)) := by
    have eq : y &&& C = projection C (outside A y) := by unfold projection outside; bv_decide
    rw [eq]; exact projectSpan C (arrives p init m a)
  have paid := Fringe.count p t nd later
  have lift := Fringe.span p bc prior
  have us : U.map (outside A) ⊆ sums (L ++ H) := by
    intro y m
    obtain ⟨w,j,rfl⟩ := List.mem_map.mp m
    have sub : sums L ⊆ sums (L ++ H) := included (fun _ n => generator (List.mem_append_left _ n))
    exact sub (arrives p init (p.2 w (u j)) (touch w j).1)
  have uz : ∀ x ∈ U.map (outside A), projection C x = 0 := by
    intro y m
    obtain ⟨w,j,rfl⟩ := List.mem_map.mp m
    have := (touch w j).2
    unfold projection outside;bv_decide
  have vs : T.map (projection C) ⊆ sums ((L ++ H).map (projection C)) := by
    have e : H.map (projection C) = H := by
      unfold H;rw [List.map_map]
      apply List.map_congr_left
      intro g _;simp only [Function.comp_apply,projection];bv_decide
    rw [List.map_append,e]
    intro y m
    obtain ⟨w,j,rfl⟩ := List.mem_map.mp m
    exact lift w (p.2 w (t j)) (later w j).1 (later w j).2.1
  have b := doubleRank ind us uz high vs
  unfold L H at b
  simp only [List.length_map,List.length_append] at b
  rw [←partition]
  omega
end MC.Peel
