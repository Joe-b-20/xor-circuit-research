import CoreFarCharge
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense MC.Bridge
set_option maxHeartbeats 14000000
noncomputable section
open Classical
variable {gs : List Gate}

def K (gs : List Gate) : Int := (packOn true gs (helpers true gs) (close gs)).length
def A (gs : List Gate) : Int :=
  10*((helpers true gs).length:Int)+2*stat true gs isFull+2*stat true gs weightedU+K gs-
    4*((allContacts true gs (helpers true gs)).length:Int)
def D (gs : List Gate) : Int :=
  18*((helpers true gs).length:Int)+3*stat true gs weightedU+K gs-
    6*((allContacts true gs (helpers true gs)).length:Int)-2*stat true gs PrivateHelper.eligible

def lossQ (gs : List Gate) := (holes true gs (close gs)).length
structure Costs (l g a m : Nat) (z s t k : Int) : Prop where
  low : 2 ≤ l
  upper : g+2 ≤ 2*l
  none : 6 ≤ s → 12 ≤ t → False
  alone : 4 ≤ s → 6 ≤ t → z = 3 ∧ g ≤ 6 ∧ g+2 < 2*l
  big : 2*l ≤ g+2 → 3 ≤ l ∧ z = 3 ∧ (2 ≤ s → 6 ≤ t → False) ∧
    (4 ≤ a ∨ (m=l ∧ s+k < 4))
  two : 8 ≤ s → 12 ≤ t → False

theorem limits {l g a m : Nat} {z s t k F Z : Int} (lo : 1 ≤ l) (hi : l ≤ 8)
    (r : 3 ≤ z) (lm : m ≤ l) (j : 0 ≤ s) (d : 0 ≤ t) (kk : k+g ≤ pairCost l)
    (f : 3*F ≤ 21+z) (h : z = 3 → F+a+1 ≤ 22-(l:Int)-z)
    (w : Z ≤ 3*(m:Int)) (e : Z ≤ 2*(m:Int)+a)
    (i : 2*(55-2*z) ≤ 4*(22-(l:Int)-z)+2*F+2*Z+k)
    (v : 4*(55-2*z)+s ≤ 10*(22-(l:Int)-z)+2*F+2*Z+k)
    (u : 6*(55-2*z)+2*(a:Int)+t ≤ 18*(22-(l:Int)-z)+3*Z+k)
    (m4 : 4 ≤ a → 6 ≤ g) (m5 : 5 ≤ a → 12 ≤ g) (m6 : 6 ≤ a → 20 ≤ g)
    (aa : a ≤ 6) : Costs l g a m z s t k := by
  have p : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pairCost] at * <;> constructor <;> intros <;> omega

theorem costs (s : Outer gs) :
    Costs (close gs).length (lossQ gs) (Lane.loaded true gs).length (Ten.active gs).length
      (b gs) (A gs) (D gs) (K gs) := by
  have c := s.c
  have ok := c.ok
  have fr := c.fr
  have z := lowerThree c s.l
  have l := ledger c s.l
  have hi := l.hi
  have part := partition gs
  have one := farOne s
  have low := (initialCap c z (by omega)).2.1
  have lm : (Ten.active gs).length ≤ (close gs).length :=
    subLen (((evenND fr).filter _).filter _) fun _ i =>
      List.mem_filter.mpr ⟨(List.mem_filter.mp i).1,decide_eq_true (four i)⟩
  have h3 : b gs = 3 → 1 ≤ (shadow gs).length := by
    intro m
    have cut := strongCut ok fr
    rw [one] at cut
    unfold b at m;omega
  have fee (n : Nat) (v : n ≤ (Lane.loaded true gs).length) : (n-1)*(n-2) ≤ lossQ gs :=
    Nat.le_trans (Nat.mul_le_mul (Nat.sub_le_sub_right v 1) (Nat.sub_le_sub_right v 2)) (loadedCost ok.1 fr)
  have g := occupied ok.1 fr (show (close gs).Nodup from (aND fr).filter _)
  have n := minimumContacts ok fr
  have h := helpCount ok fr
  have len := c.len
  have x := c.eq
  have eq := (labelCounts ok.1 fr true).2
  have O := PrivateHelper.available ok.1 fr true
  obtain ⟨m,p,u,_⟩ := payments s (H:=helpers true gs) ((ndOdd fr).filter _) (List.Subset.refl _)
  refine limits (F:=stat true gs isFull) (Z:=stat true gs weightedU)
    (by omega) (by omega) z lm p u ?_ l.cap (fun e => by have := h3 e;have := l.eq;omega)
    l.one l.two ?_ ?_ ?_ (fee 4) (fee 5) (fee 6) l.a6
  all_goals
    simp only [A,D,K,lossQ,pairCost,stat,b,Lane.loaded] at *
    omega
end
#print axioms MC.Island.costs
end MC.Island
