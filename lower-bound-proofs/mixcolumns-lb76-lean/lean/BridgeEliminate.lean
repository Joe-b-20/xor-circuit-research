import BridgeLast
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense
noncomputable section
open Classical
set_option maxHeartbeats 6200000
variable {gs : List Gate}

theorem noTwoHelpers (c : Top gs) (b2 : b gs = 2) (hh : HH true gs = 2) : False := by
  have ok := c.ok
  have fr := c.fr
  have E := (labelCounts ok.1 fr true).2
  have m : 6 ≤ score true gs := scoreBound ok fr
  have u := c.hi
  have lo : 4 ≤ (absent true gs).length := by omega
  have hi : (absent true gs).length ≤ 7 := by omega
  have jb := shadowBound ok (by omega)
  have d : (far gs).length ≤ 3 ∧ ((far gs).length = 3 → (absent true gs).length = 5) := by
    by_cases v : (absent true gs).length = 4
    · have := fourLabels c b2 v;omega
    exact smallArithmetic (by omega) (by omega) (partition gs) (saturated true gs (absent true gs)).length
      (saturationCap ok.1 fr true) jb (lowerBill c).1
  have pos : 1 ≤ (far gs).length := by
    obtain ⟨_,_,e,t,_⟩ := clash ok (by omega)
    exact List.length_pos_of_mem t
  have small : ∃ h ∈ shadow gs, uCount true gs h ≤ 1 := by
    apply Classical.byContradiction;intro no
    apply sparse c b2 lo (by omega) (by omega) d
    intro h i
    exact Nat.le_of_not_gt (fun v => no ⟨h,i,by omega⟩)
  obtain ⟨o,r,z⟩ := small
  obtain ⟨mo,ro⟩ := List.mem_filter.mp r
  have r7 : (absent true gs).length = 7 → (Lane.loaded true gs).length ≤ 3 := by
    intro eq
    have k : ((Lane.loaded true gs).length:Int) ≤ 3 :=
      (Lane.budget ok.1 fr (c.tight (by omega))).1
    omega
  have big : (absent true gs).length = 7 → 3 ≤ (Lane.loaded true gs).length →
      6 ≤ (holes true gs (close gs)).length := by
    intro eq a
    exact Nat.le_trans (Nat.mul_le_mul a (show 2 ≤ (Lane.loaded true gs).length-1 by omega))
      (independentCost c (by omega))
  have b3 : 3 ≤ (Lane.loaded true gs).length → 2 ≤ (holes true gs (close gs)).length := by
    intro t
    exact Nat.le_trans (Nat.mul_le_mul (show 2 ≤ (Lane.loaded true gs).length-1 by omega)
      (show 1 ≤ (Lane.loaded true gs).length-2 by omega)) (loadedCost ok.1 fr)
  have b4 : 4 ≤ (Lane.loaded true gs).length → 6 ≤ (holes true gs (close gs)).length := by
    intro t
    exact Nat.le_trans (Nat.mul_le_mul (show 3 ≤ (Lane.loaded true gs).length-1 by omega)
      (show 2 ≤ (Lane.loaded true gs).length-2 by omega)) (loadedCost ok.1 fr)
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
  have bonus := U.2.2.2.1 o mo (of_decide_eq_true ro) z
  refine endNumbers (F:=stat true gs isFull) (Z:=stat true gs weightedU)
    (K:=(packOn true gs H (close gs)).length) lo hi (partition gs) pos d r7
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ b3 b4 big (denseSix c (by omega) d.1)
  all_goals
    simp only [H,slack4,Lane.loaded,stat,b,pairCost] at *
    omega

/-- The budget for a selected 76-gate transpose at 97 boundary occurrences. -/
theorem lowerThree (c : Top gs) (least : Least gs.length) : 3 ≤ Y gs + HH true gs := by
  rcases choice c least with v | ⟨hh,y⟩
  · exact v
  exact False.elim (noTwoHelpers c (by unfold b;omega) hh)
end
#print axioms MC.Bridge.lowerThree
end MC.Bridge
