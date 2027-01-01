import Bridge76
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense MC.Bridge
set_option maxHeartbeats 5500000
noncomputable section
open Classical
variable {gs : List Gate}

structure Ledger (q j m a g : Nat) (b t F Z : Int) : Prop where
  hi : q ≤ 9
  low : 3 ≤ b
  a6 : a ≤ 6
  a9 : q = 9 → a ≤ 3
  shadow : 0 ≤ t
  cap : 3 * F ≤ 21 + b
  eq : F + a + j ≤ 23 - (q:Int) - b
  one : Z ≤ 3*(m:Int)
  two : Z ≤ 2*(m:Int)+a
  short : m ≤ q
  size : (g:Int) ≤ pairCost q
  four : 4*(55-2*b)+4*(j:Int)+2*t+g ≤
      10*(23-(q:Int)-b)+2*F+2*Z+pairCost q
  six : 6*(55-2*b)+6*(j:Int)+6*t+2*(a:Int)+g ≤
      18*(23-(q:Int)-b)+3*Z+pairCost q
  twenty : 20*(55-2*b)+20*(j:Int)+22*t+6*(a:Int)+3*g ≤
      64*(23-(q:Int)-b)+8*Z+3*pairCost q

theorem ledger (c : Top gs) (l : Least gs.length) :
    Ledger (absent true gs).length (shadow gs).length (Ten.active gs).length
      (Lane.loaded true gs).length (gaps gs).length (b gs) (stat true gs thin)
      (stat true gs isFull) (stat true gs weightedU) := by
  have ok := c.ok
  have fr := c.fr
  have z := lowerThree c l
  have s := c.hi
  have E := labelCounts ok.1 fr true
  have p : 0 ≤ HH true gs := by unfold HH;omega
  have hi : (absent true gs).length ≤ 9 := by omega
  have r : (absent true gs).length = 9 → (Lane.loaded true gs).length ≤ 3 := by
    intro h
    have t : ((Lane.loaded true gs).length:Int) ≤ 3 :=
      (Lane.budget ok.1 fr (c.tight (by omega))).1
    omega
  have L := Lane.laneEngaged ok.1 fr true
  have O := PrivateHelper.available ok.1 fr true
  have n := minimumContacts ok fr
  have h := helpCount ok fr
  have len := c.len
  have x := c.eq
  have j := shadowCount gs
  have fb := fullBudget ok.1 fr true
  have nn := (thinFacts gs (helpers true gs)).1
  have v := Peak.summed ok.1 fr hi (H:=helpers true gs) (List.Subset.refl _)
  simp only [test,decide_eq_true_eq] at v
  obtain ⟨v1,v2,_,v3,_⟩ := v
  have R := holeCount ok.1 fr true
  have U := separateRows ok.1 fr hi (by
    by_cases d : 1 ≤ (far gs).length
    · have := (onlyOne c z d).1;omega
    omega) (H:=helpers true gs) (List.Subset.refl _)
  refine ⟨hi,z,saturationCap ok.1 fr true,r,nn,?_,?_,?_,?_,List.length_filter_le _ _,?_,?_,?_,?_⟩
  all_goals
    simp only [Peak.account,stat,b,pairCost,Lane.loaded,gaps,Ten.active] at *
    omega

variable {q j m a g : Nat} {b t F Z : Int}

theorem single (k : Ledger q j m a g b t F Z) (x : m < q) (u : 3 ≤ q)
    (w : 4*q ≤ g+6) : j = 0 ∧ q = m+1 ∧ g < 30 := by
  obtain ⟨hi,lb,aa,s,nt,cap,eq,one,two,_,size,four,six,twenty⟩ := k
  have p : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pairCost] at * <;> omega
end
#print axioms MC.Island.single
end MC.Island
