import SevenBarrier
namespace MC.Rim
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dense MC.Next
noncomputable section
set_option maxHeartbeats 3000000
variable {gs : List Gate} {F T : List Gate} {e a : Int}

def spec (s x y : Int) (q : Nat) := decide (
    7 ≤ q ∧ (q:Int) ≤ s ∧ s ≤ 9 ∧ y+s-q ≤ 2 ∧ x=s+22)
def bound :=
  (spanI 5 9).all fun s =>
    (spanI 0 (22-s)).all fun y =>
      (List.range (s.toNat+1)).all fun q =>
        !viable76 false s (s+22) y q || spec s (s+22) y q

theorem checked : bound = true := by native_decide

def cost (gs : List Gate) := Y gs + HH false gs
def num (gs : List Gate) := (absent false gs).length
def hits (gs : List Gate) := ((allContacts false gs (helpers false gs)).length : Int)
def size (gs : List Gate) := ((helpers false gs).length : Int)
def sat (gs : List Gate) := ((loaded false gs).length : Int)
def full (gs : List Gate) := stat false gs isFull

structure Case (gs : List Gate) : Prop where
  ok : Run false gs
  fr : Fresh gs
  use : NoLeaf false gs
  q : num gs = 8 ∨ num gs = 9
  b : 0 ≤ cost gs ∧ cost gs ≤ 2
  only8 : 1 ≤ cost gs ∨ num gs = 8
  n : 54-2*cost gs ≤ hits gs
  h : size gs = 22-num gs-cost gs
  a : sat gs ≤ 3
  f : full gs + sat gs ≤ 9
  light : (num gs = 9 ∨ HH false gs ≠ 0) → sat gs ≤ 2 ∧ full gs + sat gs ≤ 7 + cost gs

theorem range (p : Stable F T e a) (n : F.length = 76) (x : X F = score false F + 22) :
    (num F = 8 ∨ num F = 9) ∧ score false F ≤ 9 ∧ cost F ≤ 2 ∧
    (1 ≤ cost F ∨ num F = 8 → Case F) := by
  have ok := p.forward
  have fr := freshLeast ok p.minimum
  have r := Ten.reverseLimits p n
  have d := Ten.both p n
  have l : score false F ≤ 9 := by omega
  have m := helpCount ok fr
  have y := Y_range F
  obtain ⟨b,q⟩ := labelCounts ok.1 fr false
  have z : 0 ≤ HH false F := by unfold HH;omega
  have low : (absent false F).length ≤ 12 := by omega
  have k : viable76 false (score false F) (score false F+22) (Y F) (absent false F).length = true := by
    rw [← x]
    simp only [viable76,G75.rankNecessary ok fr,basic ok fr n low,extras ok fr n low,Bool.and_self]
  have i := List.all_eq_true.mp checked _ (inSpan (scoreBound ok fr) l)
  have j := List.all_eq_true.mp i _ (inSpan y.1 (by omega))
  have v := List.all_eq_true.mp j (absent false F).length (List.mem_range.mpr (by omega))
  simp only [k,Bool.not_true,Bool.false_or,spec,decide_eq_true_eq] at v
  have nq : (absent false F).length ≠ 7 := fun h => sevenBarrier ok fr n h x (by omega)
  have g : num F = 8 ∨ num F = 9 := by unfold num;omega
  have u : cost F ≤ 2 := by unfold cost;omega
  refine ⟨g,l,u,fun pos => ⟨ok,fr,p.frontUse,g,⟨by unfold cost;omega,u⟩,pos,?_,?_,?_,?_,?_⟩⟩
  · have := minimumContacts ok fr
    unfold hits cost;omega
  · unfold size num cost;omega
  · have s : (loaded false F).length ≤ 3 := saturationCap ok.1 fr false
    unfold sat;omega
  · have f := fullBudget ok.1 fr false
    unfold full sat
    by_cases w : 0 < (loaded false F).length
    · have h : stat false F isFull + ((loaded false F).length : Int) + 1 ≤ 10 :=
        unionBudget ok.1 fr false w
      omega
    omega
  intro hi
  unfold num at hi pos
  have small : overflowAt false F ≤ 1 := by omega
  have f := fullBudget ok.1 fr false
  have w : sat F ≤ 2 ∧ full F + 2*sat F ≤ 10 := budget ok.1 fr small
  unfold full sat cost at *
  omega
end
#print axioms MC.Rim.range
end MC.Rim
