import CoverEight
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000

private def solo (x : Code) : List Code := if x ∈ goal then [x] else []
private def duo (x y : Code) : List Code :=
  if x ∈ goal ∧ y ∈ goal then [] else [x ^^^ y]

def packed : List Code → List Code
  | [] => []
  | x :: xs => solo x ++ xs.flatMap (duo x) ++ packed xs

private theorem headPacked {x y : Code} {L : List Code}
    (b : y ∈ L ∨ y = 0) (t : x ^^^ y ∈ goal) : x ^^^ y ∈ packed (x::L) := by
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  rcases b with b|rfl
  · right
    apply List.mem_flatMap.mpr
    have sep : ∀ i ∈ goal, ∀ j ∈ goal, i ^^^ j ∉ goal := by native_decide
    refine ⟨y,b,?_⟩
    rw [duo,if_neg (fun h => sep _ h.1 _ h.2 t)]
    exact List.mem_singleton_self _
  left
  rw [show x ^^^ (0 : Code) = x by bv_decide] at t ⊢
  rw [solo,if_pos t];exact List.mem_singleton_self _

theorem memPacked {x y : Code} {L : List Code} (a : x ∈ L ∨ x = 0) (b : y ∈ L ∨ y = 0)
    (t : x ^^^ y ∈ goal) : x ^^^ y ∈ packed L := by
  have ne : x ≠ y := by
    intro h;rw [h,show y ^^^ y = 0 by bv_decide] at t
    exact (show (0 : Code) ∉ goal by native_decide) t
  induction L with
  | nil =>
    simp only [List.not_mem_nil,false_or] at a b
    exact (ne (a.trans b.symm)).elim
  | cons z zs ih =>
    simp only [List.mem_cons,or_assoc] at a b
    rcases a with rfl|a
    · exact headPacked (b.resolve_left (Ne.symm ne)) t
    rcases b with rfl|b
    · rw [show x ^^^ y = y ^^^ x by bv_decide] at t ⊢
      exact headPacked a t
    exact List.mem_append.mpr (.inr (ih a b))

theorem boundPacked (L : List Code) (n : 2 ≤ L.length) (u : L.length ≤ 4) :
    (packed L).length ≤ if L.length = 2 then 2 else if L.length = 3 then 4 else 7 := by
  match L with
  | [] | [_] => simp at n
  | [a,b] =>
    by_cases ha : a ∈ goal <;> by_cases hb : b ∈ goal <;>
      simp [packed,duo,solo,ha,hb]
  | [a,b,c] =>
    by_cases ha : a ∈ goal <;> by_cases hb : b ∈ goal <;> by_cases hc : c ∈ goal <;>
      simp [packed,duo,solo,ha,hb,hc]
  | [a,b,c,d] =>
    by_cases ha : a ∈ goal <;> by_cases hb : b ∈ goal <;> by_cases hc : c ∈ goal <;>
      by_cases hd : d ∈ goal <;> simp [packed,duo,solo,ha,hb,hc,hd]
  | _::_::_::_::_::tail => simp at u

end MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
