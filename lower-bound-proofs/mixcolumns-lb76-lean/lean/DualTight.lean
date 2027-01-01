import DualRatio
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
variable {t : Bool} {F T : List Gate} {U : Word} {D : Test}

def contacts (t : Bool) (L : List Gate) :=
  L.filter fun g => ((eqn g).filter (core t).contains).length == 1

private theorem twoOrOne (t : Bool) (g : Gate) :
    let k := ((eqn g).filter (core t).contains).length
    k = 2*(bb t g).toNat + (k == 1).toNat := by
  have n : ¬(g.1 ∈ core t ∧ g.2 ∈ core t ∧ val g ∈ core t) := by
    rintro ⟨a,b,c⟩
    have u := boundary_odd t _ c
    rw [val,odd_additive,boundary_odd _ _ a,boundary_odd _ _ b,Bool.xor_self] at u
    exact Bool.false_ne_true u
  have eq (x : Mask) : (kind t x == K.boundary) = (core t).contains x := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,kindB,List.contains_iff_mem]
  simp only [bb,edge,eq,eqn,List.filter_cons,List.filter_nil]
  by_cases v : g.1 ∈ core t <;> by_cases w : g.2 ∈ core t <;> by_cases u : val g ∈ core t <;>
    simp [v,w,u] at n ⊢

theorem totals (t : Bool) (L : List Gate) :
    (outer t L).length = 2 * (listed t L).length + (contacts t L).length ∧
    (outer t L).length ≤ L.length + (listed t L).length ∧
    (inner t L).length + 3 * (listed t L).length ≤ 3 * L.length := by
  induction L with
  | nil => exact ⟨rfl,Nat.le_refl 0,Nat.le_refl 0⟩
  | cons g L ih =>
    let k := ((eqn g).filter (core t).contains).length
    have count : k = 2*(bb t g).toNat + (k == 1).toNat := twoOrOne t g
    have x : outer t (g::L) = ((eqn g).filter (core t).contains) ++ outer t L := by simp [outer]
    have c : (contacts t (g::L)).length = (k == 1).toNat + (contacts t L).length := by
      unfold contacts
      rw [List.filter_cons]
      change List.length (if (k == 1) = true then g::contacts t L else contacts t L) = _
      cases h : k == 1 <;> simp [Nat.add_comm,contacts]
    rw [x,List.length_append,c,List.length_cons]
    change k + _ = _ ∧ k + _ ≤ _ ∧ _
    cases b : bb t g
    · have y : inner t (g::L) = ((eqn g).filter markEven) ++ inner t L := by
        simp [inner,unpaired,b]
      have z : listed t (g::L) = listed t L := by simp [listed,b]
      have u : ((eqn g).filter markEven).length ≤ 3 := List.length_filter_le _ _
      rw [y,List.length_append,z]
      cases h : k == 1 <;> simp only [h,b,Bool.toNat_false,Bool.toNat_true] at count ⊢ <;> omega
    have y : inner t (g::L) = inner t L := by simp [inner,unpaired,b]
    have z : listed t (g::L) = label g::listed t L := by simp [listed,b]
    rw [y,z,List.length_cons]
    cases h : k == 1
    · simp only [h,b,Bool.toNat_false,Bool.toNat_true] at count ⊢;omega
    have r : k = 1 := beq_iff_eq.mp h
    simp only [h,b,Bool.toNat_true] at count;omega

/-- An equality forces the boundary occurrences to be distinct and pays for
each pair label exactly once among the other gate equations. -/
theorem tight (p : Duality t F T U) (a : Additive D)
    (eq : 2*(exposed t D).length = 3*mass (!t) T D) :
    ∃ L : List Gate, L.Sublist F ∧ L.length = mass (!t) T D ∧
      (∀ x, D (originKey t x) = seenAt x (L.flatMap eqn)) ∧
      (outer t L).length = (exposed t D).length ∧
      (inner t L).length = (listed t L).length ∧
      L.length ≤ 2*(listed t L).length ∧ 4*(listed t L).length ≤ 3*L.length := by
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
  have r := totals t L
  rw [← p.bill] at n
  exact ⟨L,m,n,f,by omega,by omega,by omega,by omega⟩

theorem fourShape (p : Duality t F T U) (a : Additive D) (v : ∃ x, D x = true)
    (eq : mass (!t) T D = 4) :
    ∃ L : List Gate, L.Sublist F ∧ L.length = 4 ∧
      (∀ x, D (originKey t x) = seenAt x (L.flatMap eqn)) ∧
      (outer t L).length = 6 ∧
      (((listed t L).length = 2 ∧ (contacts t L).length = 2) ∨
       ((listed t L).length = 3 ∧ (contacts t L).length = 0)) := by
  have six := (sharp p a v).2.2.2.2 eq
  obtain ⟨L,m,n,f,u,_,b,c⟩ := tight p a (by omega)
  have h := (totals t L).1
  exact ⟨L,m,n.trans eq,f,u.trans six,by omega⟩
#print axioms MC.Dual.tight
#print axioms MC.Dual.fourShape
end MC.Dual
