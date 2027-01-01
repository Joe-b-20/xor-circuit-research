import MustFeed
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
set_option maxHeartbeats 900000
set_option maxRecDepth 15000

def edge (x y : Code) : List Code := if x ^^^ y ∈ goal then [x ^^^ y] else []
def edges : List Code → List Code
  | [] => []
  | x :: xs => xs.flatMap (edge x) ++ edges xs

theorem edgeTriangle (x y z : Code) :
    (edge x y).length + (edge x z).length + (edge y z).length ≤ 2 := by
  have t : x ^^^ y ∈ goal → x ^^^ z ∈ goal → y ^^^ z ∉ goal := by
    intro a b
    have n := (show ∀ i ∈ goal, ∀ j ∈ goal, i ^^^ j ∉ goal by native_decide) _ a _ b
    rwa [show (x ^^^ y) ^^^ (x ^^^ z) = y ^^^ z by bv_decide] at n
  unfold edge
  split <;> split <;> split <;> simp_all

theorem memEdges {x y : Code} {L : List Code} (a : x ∈ L) (b : y ∈ L)
    (t : x ^^^ y ∈ goal) : x ^^^ y ∈ edges L := by
  have ne : x ≠ y := by
    intro h;rw [h,show y ^^^ y = 0 by bv_decide] at t
    exact (show (0 : Code) ∉ goal by decide) t
  induction L with
  | nil => simp at a
  | cons z zs ih =>
    rw [edges,List.mem_append]
    rcases List.mem_cons.mp a with rfl|ma
    · left
      exact List.mem_flatMap.mpr ⟨y,(List.mem_cons.mp b).resolve_left (Ne.symm ne),
        by simp [edge,t]⟩
    rcases List.mem_cons.mp b with rfl|mb
    · rw [show x ^^^ y = y ^^^ x by bv_decide] at t ⊢
      exact .inl (List.mem_flatMap.mpr ⟨x,ma,by simp [edge,t]⟩)
    exact .inr (ih ma mb)

theorem boundEdges (L : List Code) (n : 2 ≤ L.length) (u : L.length ≤ 4) :
    (edges (0::L)).length ≤ 2*L.length - 2 := by
  match L with
  | [] | [_] => simp at n
  | [a,b] =>
    have := edgeTriangle 0 a b
    simp only [edges,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_cons,List.length_nil]
    omega
  | [a,b,c] =>
    have := edgeTriangle 0 a b;have := edgeTriangle 0 a c
    have := edgeTriangle 0 b c;have := edgeTriangle a b c
    simp only [edges,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_cons,List.length_nil]
    omega
  | [a,b,c,d] =>
    have := edgeTriangle 0 a b;have := edgeTriangle 0 a c;have := edgeTriangle 0 a d
    have := edgeTriangle 0 b c;have := edgeTriangle 0 b d;have := edgeTriangle 0 c d
    have := edgeTriangle a b c;have := edgeTriangle a b d
    have := edgeTriangle a c d;have := edgeTriangle b c d
    simp only [edges,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_cons,List.length_nil]
    omega
  | _::_::_::_::_::tail => simp at u
end MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
