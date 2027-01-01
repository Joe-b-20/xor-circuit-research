import BridgeMixed
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense
noncomputable section
open Classical
set_option maxHeartbeats 5700000
variable {gs : List Gate}

/-- With two paid equations, at least one shadow helper must have
fewer than two contacts if there are four to eight missing labels
with the indicated bounds on long and loaded labels. -/
theorem sparse (c : Top gs) (b2 : b gs = 2) (lo : 4 ≤ (absent true gs).length)
    (hi : (absent true gs).length ≤ 8)
    (r : (absent true gs).length = 8 → (saturated true gs (absent true gs)).length ≤ 3)
    (d : (far gs).length ≤ 3 ∧ ((far gs).length = 3 → (absent true gs).length = 5))
    (a : Weak gs) : False := by
  have ok := c.ok
  have fr := c.fr
  have E := (labelCounts ok.1 fr true).2
  have jb := shadowBound ok (by omega)
  have pos : 1 ≤ (far gs).length := by
    obtain ⟨_,_,e,m,_⟩ := clash ok (by omega)
    exact List.length_pos_of_mem m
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
  have bign : 6 ≤ (Lane.loaded true gs).length → 20 ≤ (holes true gs (close gs)).length := by
    intro z
    exact Nat.le_trans (Nat.mul_le_mul (show 5 ≤ (Lane.loaded true gs).length-1 by omega)
      (show 4 ≤ (Lane.loaded true gs).length-2 by omega)) (loadedCost ok.1 fr)
  have rule := splitRule ok fr (by omega) a b2
  refine mixedNumbers (F:=stat true gs isFull) (Z:=stat true gs weightedU)
    (K:=(packOn true gs H (close gs)).length) (by omega) hi (partition gs) pos d r
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ bign rule
  all_goals
    simp only [H,slack4,slack6,Lane.loaded,stat,b,pairCost] at *
    omega

/-- A single helper-helper gate does not suffice in combination with a
single even-even gate. Two helper-helper gates are the only possible
way to pay exactly two. -/
theorem choice (c : Top gs) (least : Least gs.length) :
    3 ≤ b gs ∨ (HH true gs = 2 ∧ Y gs = 0) := by
  have z := twoNeeded c least
  have e := threeEven c
  have pos : 0 ≤ HH true gs := by unfold HH;omega
  have f := (Y_range gs).1
  by_cases k : b gs = 2
  · by_cases h : HH true gs = 1
    · have s : 6 ≤ score true gs := scoreBound c.ok c.fr
      have hi := c.hi
      have v := (labelCounts c.ok.1 c.fr true).2
      exfalso
      have d := smallArithmetic (q:=(absent true gs).length) (by omega) (by omega)
        (partition gs) (saturated true gs (absent true gs)).length
        (saturationCap c.ok.1 c.fr true) (shadowBound c.ok (by omega)) (lowerBill c).1
      refine sparse c k (by omega) (by omega) ?_ d (weak c least (by omega))
      intro m
      have r : ((saturated true gs (absent true gs)).length:Int) ≤ 3 :=
        (Lane.budget c.ok.1 c.fr (c.tight (by omega))).1
      omega
    unfold b at *;omega
  exact .inl (by omega)
end
#print axioms MC.Bridge.choice
end MC.Bridge
