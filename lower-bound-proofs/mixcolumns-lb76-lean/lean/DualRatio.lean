import DualSlice
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
variable {t : Bool} {F T : List Gate} {U : Word} {D : Test}

private def cost (p q r : Bool) : Nat := p.toNat + q.toNat + r.toNat
private def double (p q r : Bool) := (p && q) || (p && r) || (q && r)

private theorem localBound : ∀ b c d x y z : Bool,
    (b = true → x = true) → (c = true → y = true) → (d = true → z = true) →
    z = (x ^^ y) →
    2 * cost b c d + (if double b c d then 0 else cost (!x) (!y) (!z))
      ≤ 3 + (double b c d).toNat := by decide

private theorem costEq (f : Test) (g : Gate) :
    ((eqn g).filter f).length = cost (f g.1) (f g.2) (f (val g)) := by
  unfold eqn
  cases a : f g.1 <;> cases b : f g.2 <;> cases c : f (val g) <;> simp [a,b,c,cost]

private theorem localStep (t : Bool) (g : Gate) :
    2 * ((eqn g).filter (core t).contains).length +
      (if bb t g then 0 else ((eqn g).filter markEven).length) ≤ 3 + (bb t g).toNat := by
  have link (x) (i : (core t).contains x) := boundary_odd t _ (List.contains_iff_mem.mp i)
  have r := localBound _ _ _ _ _ _ (link g.1) (link g.2) (link (val g)) (odd_additive _ _)
  have eq : bb t g = double ((core t).contains g.1) ((core t).contains g.2)
      ((core t).contains (val g)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bb,edge,double,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,kindB,List.contains_iff_mem]
  rw [eq,costEq,costEq]
  exact r

theorem totalCost (t : Bool) (L : List Gate) :
    2 * (outer t L).length + (inner t L).length ≤ 3 * L.length + (listed t L).length := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons g L ih =>
    have u := localStep t g
    have x : outer t (g::L) = ((eqn g).filter (core t).contains) ++ outer t L := by
      simp [outer]
    rw [x,List.length_append,List.length_cons]
    cases b : bb t g
    · have y : inner t (g::L) = ((eqn g).filter markEven) ++ inner t L := by
        simp [inner,unpaired,b]
      have z : listed t (g::L) = listed t L := by simp [listed,b]
      rw [y,List.length_append,z]
      simp [b] at u;omega
    have y : inner t (g::L) = inner t L := by simp [inner,unpaired,b]
    have z : listed t (g::L) = label g::listed t L := by simp [listed,b]
    rw [y,z,List.length_cons]
    simp [b] at u;omega

/-- Every linear test marks at most three boundary signals per two units of
opposite response weight, including tests independent of helper choices. -/
theorem ratio (p : Duality t F T U) (a : Additive D) :
    2 * (exposed t D).length ≤ 3 * mass (!t) T D := by
  obtain ⟨L,m,n,f⟩ := slice p.recd a
  have nd : (listed t L).Nodup :=
    (listedND p.ok.1 p.fr t).sublist ((m.filter (bb t)).map label)
  have i := paid nd f a
  have b := totalCost t L
  have d : (core t).Nodup := by cases t <;> native_decide
  have w : (exposed t D).Nodup := by unfold exposed support;exact d.filter _
  have j : (exposed t D).length ≤ (outer t L).length := by
    apply subLen w
    intro x s
    obtain ⟨k,v⟩ := List.mem_filter.mp s
    change D (originKey t x) = true at v
    rw [f] at v
    exact List.mem_filter.mpr ⟨seenMem v,List.contains_iff_mem.mpr k⟩
  rw [p.bill,← n]
  omega

theorem sharp (p : Duality t F T U) (a : Additive D) (n : ∃ x, D x = true) :
    6 ≤ (exposed t D).length ∧ 2 * (exposed t D).length ≤ 3 * mass (!t) T D ∧
      mass (!t) T D % 2 = 0 ∧ 4 ≤ mass (!t) T D ∧
      (mass (!t) T D = 4 → (exposed t D).length = 6) := by
  obtain ⟨b,_,v,k⟩ := floor p a n
  have j := ratio p a
  exact ⟨b,j,v,k,by omega⟩
#print axioms MC.Dual.ratio
#print axioms MC.Dual.sharp
end MC.Dual
