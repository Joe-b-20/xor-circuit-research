import TagPress
namespace MC.Reverse.Label
open MC.Short MC.Sharing MC.Dual MC.Matching
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
variable {t : Bool} {F T G : List Gate} {U V W : Word} {d : Vector} {x : Mask} {e a : Int}
/-- A boundary tag that occurs exactly once. -/
def singleCore (t : Bool) (U : Word) (x : Mask) := (core t).contains x && U.count x == 1

/-- A four- or five-way incidence pays for one extra slot because
four distinct boundary tags cannot sum to zero and five have odd parity. -/
def tax (d : Nat) := (d - 4) + (if d = 4 ∨ d = 5 then 1 else 0)

def totalTax (F : List Gate) := (((wires F).filter ev).map fun x => tax (degreeAt F x)).sum

theorem paid (t : Bool) (z : xx W = 0) (sub : ∀ y, W.count y ≤ U.count y) :
    (W.filter (singleCore t U)).length + tax W.length ≤ 2*(W.length-2) := by
  have le : (W.filter (singleCore t U)).length ≤ (W.filter (singleOdd U)).length := by
    suffices aux : ∀ L : Word, (L.filter (singleCore t U)).length ≤ (L.filter (singleOdd U)).length from aux W
    intro L
    induction L with
    | nil => simp
    | cons x L ih =>
      rw [List.filter_cons,List.filter_cons]
      by_cases h : singleCore t U x = true
      · have p := h
        simp [singleCore] at p
        have a : singleOdd U x = true := by simp [singleOdd,boundary_odd _ _ p.1,p.2]
        rw [if_pos a,if_pos h];simp [ih]
      rw [if_neg h];split <;> first | assumption | (rw [List.length_cons]; omega)
  have a := List.length_filter_le (singleCore t U) W
  have k := labelCap z sub
  unfold tax
  split
  next h =>
    have neq : (W.filter (singleCore t U)).length ≠ W.length := by
      intro eq
      have all := List.length_filter_eq_length_iff.mp eq
      have inCore : W ⊆ core t := by
        intro x m;have := all x m;simp [singleCore] at this;exact this.1
      have nd : W.Nodup := by
        apply List.nodup_iff_count.mpr
        intro x
        by_cases m : x ∈ W
        · have b := all x m
          simp [singleCore] at b;have := sub x;omega
        rw [List.count_eq_zero_of_not_mem m];omega
      have := Dual.zeroSix nd inCore z (by omega)
      omega
    omega
  omega

theorem coreCap (p : Duality t F T U) (cost : Least F.length) :
    (U.filter (singleCore (!t) U)).length + totalTax F ≤ 2*mass t F ev := by
  refine Nat.le_trans (Nat.add_le_add_right (cover _ p.recd (evenCover p.ok)) _) ?_
  unfold mass totalTax
  generalize hw : (wires F).filter ev = W
  have sub : ∀ x ∈ W, oddMask x = false := by
    subst W; intro x m; simpa [ev] using (List.mem_filter.mp m).2
  clear hw
  induction W with
  | nil => simp
  | cons x W ih =>
    specialize ih (fun _ m => sub _ (List.mem_cons_of_mem _ m))
    have out : x ∉ core t := fun k => by
      have a := sub x List.mem_cons_self
      rw [boundary_odd t _ k] at a; contradiction
    obtain ⟨l,z,u⟩ := atWire p.recd (proper p.ok cost) x
    rw [away out] at z
    have cap := paid (!t) z u
    rw [l] at cap
    simp only [List.map_cons,List.sum_cons,weight,if_neg out] at *
    omega

theorem taxPressure (p : Duality t F T U) (q : Duality (!t) T F V)
    (cost : Least F.length) (same : F.length = T.length)
    (z : (mass t F oddMask : Int) = 2*X F) :
    Rim.load (!t) T + 4*X F + totalTax F ≤
    64 + 2*(F.length : Int) + 2*(overflowAt (!t) T : Int) := by
  have r := rimCount p (W:=core (!t)) (fun _ m => m)
  have l : (core (!t)).length = 64 := by cases t <;> rfl
  rw [l] at r
  have d : ((core (!t)).filter fun x => U.count x == 1).length ≤
      (U.filter (singleCore (!t) U)).length := by
    apply subLen ((endpoints (!t)).2.2.2.2.2.2.1.filter _)
    intro x i
    obtain ⟨m,c⟩ := List.mem_filter.mp i
    simp at c
    exact List.mem_filter.mpr ⟨List.count_pos_iff.mp (by omega),by simp [singleCore,m,c]⟩
  have b := coreCap p cost
  have e := massBalance q same z
  unfold Rim.load overflowAt
  omega

#print axioms taxPressure
end MC.Reverse.Label
