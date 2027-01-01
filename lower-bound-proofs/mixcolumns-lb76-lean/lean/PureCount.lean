import SideCore
import Bipolar
import Contact

namespace MC.Side.PureCount
open MC.Reverse MC.Bipolar

abbrev Low := BitVec 4
def lo (x : Val) := x.extractLsb' 0 4
def anchors : List Val := [1,2,4,8] ++ targets

def Covers (A : List Val) (T : List (List Low)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ^^^ y = z → lo x ≠ 0 → lo y ≠ 0 → lo z ≠ 0 →
    ∃ t ∈ T, t.Perm [lo x,lo y,lo z]

def extra (A : List Val) (z : Val) :=
  (A.filter fun x => decide (x < (x ^^^ z)) && A.contains (x ^^^ z)).map
    fun x => [lo x,lo (x ^^^ z),lo z]

private theorem extend {A T} (h : Covers A T) (z : Val) :
    Covers (z::A) (extra A z ++ T) := by
  have hit {x y : Val} (mx : x ∈ A) (my : y ∈ A) (e : x ^^^ y = z) (nz : lo z ≠ 0) :
      ∃ t ∈ extra A z, t.Perm [lo x,lo y,lo z] := by
    have n : x ≠ y := by intro u; unfold lo at nz; bv_decide
    rcases (show x < y ∨ y < x by bv_decide) with l|l
    · have k : x ^^^ z = y := by bv_decide
      have m : x ∈ A.filter (fun v => decide (v < (v ^^^ z)) && A.contains (v ^^^ z)) :=
        List.mem_filter.mpr ⟨mx,by simp [k,l,my]⟩
      exact ⟨_, List.mem_map_of_mem (f:=fun v => [lo v,lo (v ^^^ z),lo z]) m, by dsimp only; rw [k]⟩
    have k : y ^^^ z = x := by bv_decide
    have m : y ∈ A.filter (fun v => decide (v < (v ^^^ z)) && A.contains (v ^^^ z)) :=
      List.mem_filter.mpr ⟨my,by simp [k,l,mx]⟩
    exact ⟨_, List.mem_map_of_mem (f:=fun v => [lo v,lo (v ^^^ z),lo z]) m, by dsimp only; rw [k]; exact .swap ..⟩
  intro x mx y my w mw e nx ny nw
  rcases List.mem_cons.mp mx with rfl|a
  · have b := (List.mem_cons.mp my).resolve_left (by unfold lo at nw;bv_decide)
    have c := (List.mem_cons.mp mw).resolve_left (by unfold lo at ny;bv_decide)
    obtain ⟨t,m,q⟩ := hit b c (by bv_decide) nx
    exact ⟨_,List.mem_append_left _ m,q.trans ((List.Perm.cons _ (.swap ..)).trans (.swap ..))⟩
  rcases List.mem_cons.mp my with rfl|b
  · have c := (List.mem_cons.mp mw).resolve_left (by unfold lo at nx;bv_decide)
    obtain ⟨t,m,q⟩ := hit a c (by bv_decide) ny
    exact ⟨_,List.mem_append_left _ m,q.trans (.cons _ (.swap ..))⟩
  rcases List.mem_cons.mp mw with rfl|c
  · obtain ⟨t,m,q⟩ := hit a b e nw
    exact ⟨_,List.mem_append_left _ m,q⟩
  obtain ⟨t,m,q⟩ := h x a y b w c e nx ny nw
  exact ⟨_,List.mem_append_right _ m,q⟩

private theorem initial : Covers anchors [] := by
  have k : ∀ x ∈ anchors, ∀ y ∈ anchors, x ^^^ y ∉ anchors := by native_decide
  intro x a y b z c e
  exact (k x a y b (e.symm ▸ c)).elim

def toll (p : Nat) : Nat := if p = 0 then 8 else if p = 1 then 7 else 4

private theorem small : ∀ x : Val, lo x ≠ 0 →
    (extra anchors x).length + 12 ≤ (distinctKeys lo (base ++ targets ++ [x])).length := by
  native_decide

private theorem pair : ∀ x y : Val, lo x ≠ 0 → lo y ≠ 0 →
    (extra (y::anchors) x ++ extra anchors y).length ≤ 4 := by
  native_decide

private theorem thirteen (L : List Val) :
    13 ≤ (distinctKeys lo (base ++ targets ++ L)).length := by
  have l : (distinctKeys lo (base ++ targets)).length = 13 := by native_decide
  rw [←l]
  apply subLen (nodup ..)
  intro v h
  obtain ⟨x,m,rfl⟩ := (spec ..).mp h
  exact MC.Bipolar.mem lo (List.mem_append_left _ m)

theorem triangleBudget (L : List Val) (n : L.length ≤ 2) (nz : ∀ x ∈ L, lo x ≠ 0) :
    ∃ T : List (List Low),
    (∀ x ∈ base ++ targets ++ L, ∀ y ∈ base ++ targets ++ L,
      x ^^^ y ∈ base ++ targets ++ L → lo x ≠ 0 → lo y ≠ 0 → lo (x ^^^ y) ≠ 0 →
      ∃ t ∈ T, t.Perm [lo x,lo y,lo (x ^^^ y)]) ∧
    5 + T.length + toll L.length ≤ (distinctKeys lo (base ++ targets ++ L)).length := by
  have sub (v : Val) (w : v ∈ base ++ targets ++ L) (z : lo v ≠ 0) : v ∈ L ++ anchors := by
    have f : ∀ t ∈ base ++ targets, lo t ≠ 0 → t ∈ anchors := by native_decide
    rcases List.mem_append.mp w with a|a
    · exact List.mem_append_right _ (f v a z)
    exact List.mem_append_left _ a
  suffices ∃ T, Covers (L ++ anchors) T ∧
      5 + T.length + toll L.length ≤ (distinctKeys lo (base ++ targets ++ L)).length by
    obtain ⟨T,t,v⟩ := this
    refine ⟨T,?_,v⟩
    intro x mx y my w nx ny nw
    exact t _ (sub _ mx nx) _ (sub _ my ny) _ (sub _ w nw) rfl nx ny nw
  match L with
  | [] => exact ⟨[],initial,thirteen []⟩
  | [x] =>
    refine ⟨_,extend initial x,?_⟩
    have := small x (nz x (by simp))
    simp only [List.append_nil,show toll [x].length = 7 by rfl]
    omega
  | [x,y] =>
    refine ⟨_,extend (extend initial y) x,?_⟩
    have := pair x y (nz x (by simp)) (nz y (by simp))
    have := thirteen [x,y]
    simp only [List.append_nil,show toll [x,y].length = 4 by rfl]
    omega
  | _::_::_::_ => simp at n
end MC.Side.PureCount
