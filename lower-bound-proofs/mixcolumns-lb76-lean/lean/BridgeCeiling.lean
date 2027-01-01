import BridgeEliminate
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense
noncomputable section
open Classical
set_option maxHeartbeats 6400000
variable {gs : List Gate}

theorem rangeSmall {q l d : Nat} {z f j : Int}
    (p : l+d = q) (r : q ≤ 5) (s : 4 ≤ z+j)
    (none : j = 0 → 3+(d:Int) ≤ z) (non : 1 ≤ d) (nj : 0 ≤ j) (h : z ≤ 23-(q:Int)) (v : 3*f ≤ 21+z)
    (a : 4*(55-2*z)+4*j ≤ 10*(23-(q:Int)-z)+2*f+6*(l:Int)+pairCost q)
    (k : l = 0 ∧ q ≤ 2 → 55-2*z ≤ 2*(23-(q:Int)-z)+f) :
    d ≤ 2 ∧ 2 ≤ q ∧ (d = 2 → 4 ≤ q) := by
  have m : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [pairCost] at a <;> omega

theorem initialCap (c : Top gs) (z : 3 ≤ b gs) (pos : 1 ≤ (far gs).length) :
    (far gs).length ≤ 2 ∧ 2 ≤ (absent true gs).length ∧ ((far gs).length = 2 → 4 ≤ (absent true gs).length) := by
  have ok := c.ok
  have fr := c.fr
  have e := labelCounts ok.1 fr true
  have hi := c.hi
  have x := c.eq
  have len := c.len
  have he : 0 ≤ HH true gs := by unfold HH;omega
  have u : (absent true gs).length ≤ 9 := by omega
  have a : 4 ≤ b gs + ((shadow gs).length:Int) := by
    have t := strongCut ok fr
    by_cases m : (shadow gs).length = 0
    · rw [m] at t;simp only [Int.natCast_zero,Int.zero_mul] at t
      unfold b;omega
    omega
  by_cases m : 6 ≤ (absent true gs).length
  · have r : (absent true gs).length = 9 → (saturated true gs (absent true gs)).length ≤ 3 := by
      intro q
      have t : ((saturated true gs (absent true gs)).length:Int) ≤ 3 :=
        (Lane.budget ok.1 fr (c.tight (by omega))).1
      omega
    exact ⟨(capArithmetic m u (partition gs) (saturationCap ok.1 fr true) r a (lowerBill c)).1,by omega,by omega⟩
  have n := minimumContacts ok fr
  have h := helpCount ok fr
  have f := fullBudget ok.1 fr true
  have j := shadowCount gs
  have A : (engaged true gs (absent true gs)).length ≤ (close gs).length :=
    subLen (((evenND fr).filter _).filter _) fun _ i =>
      List.mem_filter.mpr ⟨(List.mem_filter.mp i).1,decide_eq_true (four i)⟩
  have L := (Lane.laneEngaged ok.1 fr true).1
  have R := holeCount ok.1 fr true
  have v := Peak.summed ok.1 fr u (H:=helpers true gs) (List.Subset.refl _)
  simp only [test,decide_eq_true_eq] at v
  have i := v.2.1
  have k := v.2.2.2.2.2.2.1
  clear v
  have nn := (thinFacts gs (helpers true gs)).1
  have none : ((shadow gs).length:Int) = 0 → 3+((far gs).length:Int) ≤ b gs := by
    intro t
    have k := strongCut ok fr
    rw [t,Int.zero_mul] at k;unfold b;omega
  apply rangeSmall (f:=stat true gs isFull) (partition gs) (by omega) a none pos
  all_goals
    simp only [Peak.account,stat,pairCost,b] at *
    omega

theorem capNumbers {q l d a g : Nat} {F Z K b : Int}
    (u : q ≤ 9) (p : l+d = q) (w : d ≤ 2 ∧ 2 ≤ q ∧ (d = 2 → 4 ≤ q))
    (low : 3 ≤ b) (f : 3*F ≤ 21+b)
    (v : Z ≤ 3*(l:Int)) (z : Z ≤ 2*(l:Int)+a)
    (i : 4*(55-2*b) ≤ 10*(23-(q:Int)-b)+2*F+2*Z+K+2*pairCost d)
    (c : 6*(55-2*b)+2*(a:Int) ≤ 18*(23-(q:Int)-b)+3*Z+K+3*pairCost d)
    (k : K+g ≤ pairCost l)
    (t : 3 ≤ a → 2 ≤ g) (r : 4 ≤ a → 6 ≤ g)
    (s : 5 ≤ a → 12 ≤ g) (b6 : 6 ≤ a → 20 ≤ g) (aa : a ≤ 6)
    (non : 1 ≤ d) :
    d = 1 ∧ b ≤ 7 ∧ (4 ≤ q → b ≤ 4) := by
  have h : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 := by omega
  have e : d = 1 ∨ d = 2 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases e with rfl|rfl <;>
    have tl := Nat.eq_sub_of_add_eq p <;> subst l <;>
    simp only [pairCost] at i c k <;> omega

theorem onlyOne (c : Top gs) (z : 3 ≤ b gs) (pos : 1 ≤ (far gs).length) :
    (far gs).length = 1 ∧ b gs ≤ 7 ∧ (4 ≤ (absent true gs).length → b gs ≤ 4) := by
  have ok := c.ok
  have fr := c.fr
  have s := c.hi
  have E := (labelCounts ok.1 fr true).2
  have p : 0 ≤ HH true gs := by unfold HH;omega
  have hi : (absent true gs).length ≤ 9 := by omega
  have d := initialCap c z pos
  let H := helpers true gs
  have A : (engaged true gs (absent true gs)).length ≤ (close gs).length :=
    subLen (((evenND fr).filter _).filter _) fun _ i =>
      List.mem_filter.mpr ⟨(List.mem_filter.mp i).1,decide_eq_true (four i)⟩
  have L := Lane.laneEngaged ok.1 fr true
  have O := PrivateHelper.available ok.1 fr true
  have n := minimumContacts ok fr
  have h := helpCount ok fr
  have len := c.len
  have x := c.eq
  have j := shadowCount gs
  have fb := fullBudget ok.1 fr true
  have eq := (labelCounts ok.1 fr true).1
  have U := separateRows ok.1 fr (by omega) (by omega) (H:=H) (List.Subset.refl _)
  have V := occupied ok.1 fr (show (close gs).Nodup from (aND fr).filter _)
  have W := packOnSize (H:=helpers true gs) (t:=true) ok.1 fr ((ndOdd fr).filter _) (List.Subset.refl _)
    (show (far gs).Nodup from (aND fr).filter _)
  have pay (m : Nat) (v : m ≤ (Lane.loaded true gs).length) :
      (m-1)*(m-2) ≤ (holes true gs (close gs)).length :=
    Nat.le_trans (Nat.mul_le_mul (Nat.sub_le_sub_right v 1) (Nat.sub_le_sub_right v 2)) (loadedCost ok.1 fr)
  refine capNumbers (F:=stat true gs isFull) (Z:=stat true gs weightedU)
    (K:=(packOn true gs H (close gs)).length) hi (partition gs) d z
    ?_ ?_ ?_ ?_ ?_ ?_ (pay 3) (pay 4) (pay 5) (pay 6) (saturationCap ok.1 fr true) pos
  all_goals
    simp only [H,stat,b,pairCost,Lane.loaded] at *
    omega
end
#print axioms MC.Bridge.onlyOne
end MC.Bridge
