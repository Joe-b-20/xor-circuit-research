import ArmFourLaw
namespace MC.Demand
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual MC.Matching
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500
variable {F T : List Gate} {t : Bool} {U V : Word} {i : Nat}

private theorem negated {b : Bool} (q : b = true) (v : (!b) = true) : False := by simp [q] at v

theorem someRich (h : 1 ≤ pop t F i) : ∃ x, Rich t F x ∧ site t x = i := by
  have m : 0 < (groupAt t F i).length := h
  obtain ⟨x,z⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos m)
  exact ⟨x,inGroup z⟩

/-- A full pair flanked by three occupied sites must spend at least
one unit of overflow in its own program. -/
theorem fourSites (p : Duality t F T U) (q : Duality (!t) T F V) (i : Nat)
    (a : 2 ≤ pop t F i) (b : 1 ≤ pop t F (nextSite t i))
    (c : 1 ≤ pop (!t) T i) (d : 1 ≤ pop (!t) T (nextSite (!t) i)) :
    1 ≤ overflowAt t F := by
  obtain ⟨h,k,s,u⟩ := (perPosition p i).2 a
  obtain ⟨r,ar,v⟩ := someRich b
  obtain ⟨y,ay,o⟩ := someRich c
  obtain ⟨z,az,j⟩ := someRich d
  have ne : y ≠ z := fun l => diff (!t) i (j.symm.trans ((congrArg (site (!t)) l.symm).trans o))
  have nv : site t r = nextSite t (site t h) := by rw [v,u]
  have g := List.all_eq_true.mp (checkFour t) _ (s.mem p)
  unfold fourTest at g
  rw [loc_duo,u] at g
  have v1 := List.all_eq_true.mp g _ (locatedAt p ar v)
  rcases Bool.or_eq_true_iff.mp v1 with ans|alt
  · exact tripleBill p s ar nv ans
  have v2 := List.all_eq_true.mp alt _ (locatedAt q ay o)
  have ty := freeTag p s ar nv (p.used ay.1)
  have tz := freeTag p s ar nv (p.used az.1)
  have w := (Bool.or_eq_true_iff.mp v2).resolve_left (negated ty)
  have v3 := List.all_eq_true.mp w _ (locatedAt q az j)
  have sub := sharedTag p q s ar nv
  have nd : (core t).Nodup := by cases t <;> native_decide
  have safe := armCap q az (nd.filter _) sub
  rcases Bool.or_eq_true_iff.mp v3 with a|a
  · rcases Bool.or_eq_true_iff.mp a with l|l
    · exact False.elim (negated tz l)
    obtain ⟨x,mv,test⟩ := List.any_eq_true.mp l
    exact False.elim (Bool.false_ne_true ((noBoth q ay az ne (sub mv)).symm.trans test))
  exact False.elim (negated safe a)
#print axioms MC.Demand.fourSites
end MC.Demand
