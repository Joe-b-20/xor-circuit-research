import LowFast
namespace MC.MixedCheck
set_option maxHeartbeats 8000000

def reject2 (T : List V) (x y : V) :=
  let R := T.filter fun t => odd t && t != x && t != y && !seeds.contains t
  Nat.repeat (prune (seeds ++ T)) 5 R

def rule2 (T : List V) (x y : V) :=
  let O := reject2 T x y
  goals.any (fun t => O.contains t) &&
    O.all fun t => T.contains t && odd t && t != x && t != y && !seeds.contains t &&
      !(found ((seeds ++ T).filter fun z => !O.contains z) t)

theorem checked2 : ∀ a : V, (0 :: a :: goals).all fun x =>
    (0 :: a :: goals).all (rule2 (a::goals) x) := by native_decide

theorem cert2 (a x y : V) :
    ∃ O : List V, (∃ t ∈ goals, t ∈ O) ∧
    ∀ t ∈ O, odd t ∧ t ≠ x ∧ t ≠ y ∧ t ∉ seeds ∧
      ∀ u ∈ seeds ++ (a :: goals), ∀ v ∈ seeds ++ (a :: goals),
        u ∉ O → v ∉ O → u ^^^ v ≠ t := by
  let T := a :: goals
  let f := fun z => if z ∈ T then z else (0 : V)
  have run (z : V) : f z ∈ 0 :: T := by unfold f;split <;> simp_all
  let O := reject2 T (f x) (f y)
  have g := List.all_eq_true.mp (List.all_eq_true.mp (checked2 a) (f x) (run x)) (f y) (run y)
  obtain ⟨j,h⟩ := Bool.and_eq_true_iff.mp g
  obtain ⟨v,u,r⟩ := List.any_eq_true.mp j
  refine ⟨O,⟨v,u,List.contains_iff_mem.mp r⟩,?_⟩
  intro t m
  have facts := List.all_eq_true.mp h t m
  simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true', List.contains_iff_mem] at facts
  obtain ⟨⟨⟨⟨⟨mem,b⟩,c⟩,d⟩,e⟩,q⟩ := facts
  have ne : t ≠ x := by intro eq; subst x; exact c (by unfold f;exact (if_pos mem).symm)
  have ne' : t ≠ y := by intro eq; subst y; exact d (by unfold f;exact (if_pos mem).symm)
  refine ⟨b,ne,ne',by simpa using e,?_⟩
  intro u hu v hv nu nv eq
  have z : found ((seeds ++ T).filter fun x => !O.contains x) t := by
    apply List.any_eq_true.mpr
    refine ⟨u,List.mem_filter.mpr ⟨hu,by simpa using nu⟩,?_⟩
    rw [show t ^^^ u = v by bv_decide]
    exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hv,by simpa using nv⟩)
  exact Bool.false_ne_true (q.symm.trans z)

/-- Two arbitrary values and all their sums have at most two distinct
odd values, even when one of the values is zero. -/
theorem oddTwo (a b : V) :
    ∃ r s : V, ∀ x y : V, (x = 0 ∨ x = a ∨ x = b) → (y = 0 ∨ y = a ∨ y = b) →
      odd (x ^^^ y) → x ^^^ y = r ∨ x ^^^ y = s := by
  refine ⟨if odd a then a else a ^^^ b, if odd a then (if odd b then b else a ^^^ b) else b,?_⟩
  intro x y h k v
  unfold odd V at *
  bv_decide
end MC.MixedCheck
