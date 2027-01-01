import BridgeFork
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense
noncomputable section
open Classical
set_option maxHeartbeats 5800000
variable {gs : List Gate}

theorem smallArithmetic {q l d : Nat} {z : Int} (m : 5 ≤ q) (u : q ≤ 8)
    (p : l+d = q) (a : Nat) (v : a ≤ 6) (j : 4 ≤ z)
    (k : 354 + 2*(a:Int) + 6*(z-4) ≤
      18*(23-(q:Int)) + 3*min (3*(l:Int)) (2*(l:Int)+a) + Five.limit q) :
    d ≤ 3 ∧ (d = 3 → q = 5) := by
  have h : q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by omega
  rcases h with rfl|rfl|rfl|rfl <;>
    simp only [Five.limit,Five.reserve,pairCost] at k <;> omega

theorem oneNumbers {q l d a g : Nat} {F Z K : Int}
    (m : 5 ≤ q) (u : q ≤ 8) (p : l+d = q) (x : 1 ≤ d)
    (y : d ≤ 3 ∧ (d = 3 → q = 5)) (r : q = 8 → a ≤ 3)
    (f : F ≤ 7) (j : F+a+3 ≤ 22-(q:Int))
    (z : Z ≤ 3*(l:Int)) (w : Z ≤ 2*(l:Int)+a)
    (i : 212 ≤ 10*(22-(q:Int))+2*F+2*Z+K+2*pairCost d)
    (c : 318+2*(a:Int) ≤ 18*(22-(q:Int))+3*Z+K+3*pairCost d)
    (k : K+g ≤ pairCost l)
    (s : d = 1 → 4*l ≤ g+6) (t : d = 2 → 2*l ≤ g+2) : False := by
  have h : q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by omega
  have e : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> rcases e with rfl|rfl|rfl <;>
    have tl := Nat.eq_sub_of_add_eq p <;> subst l <;>
    simp only [pairCost] at i c k <;> omega

theorem twoNeeded (c : Top gs) (least : Least gs.length) : 2 ≤ b gs := by
  apply Int.le_of_not_gt;intro low
  have ok := c.ok
  have fr := c.fr
  have s := c.hi
  have E := (labelCounts ok.1 fr true).2
  have p : 0 ≤ HH true gs := by unfold HH;omega
  have h0 := threeEven c
  have nz := (Y_range gs).1
  have w : b gs = 1 ∧ HH true gs = 1 := by unfold b at *;omega
  have a := weak c least (by omega)
  have min : 6 ≤ score true gs := scoreBound ok fr
  have lo : 5 ≤ (absent true gs).length := by omega
  have hi : (absent true gs).length ≤ 8 := by omega
  have cap : (saturated true gs (absent true gs)).length ≤ 6 := saturationCap ok.1 fr true
  have jb := shadowBound ok (by omega)
  have d := smallArithmetic lo hi (partition gs) _ cap jb (lowerBill c).1
  have pos : 1 ≤ (far gs).length := by
    obtain ⟨_,_,e,m,_⟩ := clash ok (by omega)
    exact List.length_pos_of_mem m
  have r : (absent true gs).length = 8 → (saturated true gs (absent true gs)).length ≤ 3 := by
    intro eq
    have k : ((saturated true gs (absent true gs)).length:Int) ≤ 3 :=
      (Lane.budget ok.1 fr (c.tight (by omega))).1
    omega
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
  have U := separateRows ok.1 fr (by omega) d.1 (H:=H) (List.Subset.refl _)
  have V := occupied ok.1 fr (show (close gs).Nodup from (aND fr).filter _)
  have W := packOnSize (H:=helpers true gs) (t:=true) ok.1 fr ((ndOdd fr).filter _) (List.Subset.refl _)
    (show (far gs).Nodup from (aND fr).filter _)
  refine oneNumbers (F:=stat true gs isFull) (Z:=stat true gs weightedU)
    (K:=(packOn true gs H (close gs)).length) lo hi (partition gs) pos d r
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (oneLong ok fr a (by omega)) (twoLong ok fr a (by omega))
  all_goals
    simp only [H,stat,b,pairCost] at *
    omega
end
#print axioms MC.Bridge.twoNeeded
end MC.Bridge
