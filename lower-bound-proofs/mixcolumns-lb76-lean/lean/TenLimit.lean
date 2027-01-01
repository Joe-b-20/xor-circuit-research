import TenRates
namespace MC.Ten
open MC.Short MC.Sharing MC.Reverse MC.Next
set_option maxRecDepth 7200
set_option maxHeartbeats 5300000

def leastJ (y b : Int) (q A : Nat) : Int :=
  if A = q ∧ (y < 3 ∨ q = 0) then 1 else if A+1 = q then max 0 (3-b) else 0

def cap (s x y : Int) (q A a : Nat) : Sheet :=
  let h := 44-x-y
  let b := y+s-q
  ⟨32+h+q-b,h,(x+y-q)/3,min (3*(A:Int)) (2*(A:Int)+a),b-4+q-A,-(a:Int),
    Five.limit q,pairCost q-Lane.lostPairs a,-leastJ y b q A,b-3⟩

def passes (s x y : Int) (q A a : Nat) :=
  decide (A = q → 3 ≤ y+s-q) && tests q (cap s x y q A a)

variable {gs : List Gate}
theorem necessary (ok : Run true gs) (fr : Fresh gs) (n : gs.length = 76)
    (low : (absent true gs).length ≤ 12) :
    passes (score true gs) (X gs) (Y gs) (absent true gs).length (active gs).length
      (Lane.loaded true gs).length := by
  have c := combined ok
  have k := (labelCounts ok.1 fr true).2
  dsimp only at c
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
  have j : leastJ (Y gs) (Y gs + score true gs - (absent true gs).length)
      (absent true gs).length (active gs).length ≤ stat true gs emptyRow := by
    unfold leastJ
    split
    · omega
    split <;> omega
  have m := minimumContacts ok fr
  have h := helpCount ok fr
  have r := (labelCounts ok.1 fr true).1
  have f := fullBudget ok.1 fr true
  have L := Lane.laneEngaged ok.1 fr true
  have B := globalColors ok fr
  have d := PrivateHelper.available ok.1 fr true
  have p := Five.packing ok.1 fr true
  have w := Lane.pathBudget ok.1 fr true
  have t := Dense.transposeCost ok
  simp only [wide,needBits,if_true,Int.natCast_one,Int.one_mul] at L B
  refine larger _ _ (summed ok.1 fr low (H:=helpers true gs) (List.Subset.refl _))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [costs,cap,stat,active,Lane.loaded] at *
    omega

def noneAt (s x y : Int) (q : Nat) :=
  !viable76 true s x y q ||
    (List.range (q+1)).all fun A => (List.range 7).all fun a => !passes s x y q A a

def wall (lo hi : Int) :=
  (spanI lo hi).all fun s =>
    (spanI (s+23) 44).all fun x =>
      (spanI 0 (44-x)).all fun y =>
        (List.range (s.toNat+1)).all (noneAt s x y)

theorem finite : wall 6 11 = true := by native_decide

/-- The transpose cannot visit its boundary 99 times at 76 gates in this range. -/
theorem ceiling (ok : Run true gs) (fr : Fresh gs) (n : gs.length = 76)
    (hi : score true gs ≤ 11) : X gs ≤ score true gs + 22 := by
  have m := helpCount ok fr
  have y := Y_range gs
  have q := (labelCounts ok.1 fr true).2
  have z : 0 ≤ HH true gs := by unfold HH;omega
  have l : (absent true gs).length ≤ 12 := by omega
  have k : viable76 true (score true gs) (X gs) (Y gs) (absent true gs).length = true := by
    simp only [viable76,G75.rankNecessary ok fr,basic ok fr n l,extras ok fr n l,Bool.and_self]
  apply Int.le_of_not_gt
  intro high
  have f := List.all_eq_true.mp finite _ (inSpan (scoreBound ok fr) hi)
  have g := List.all_eq_true.mp f (X gs) (inSpan (by omega) (by omega))
  have r := List.all_eq_true.mp g _ (inSpan y.1 (by omega))
  have v := List.all_eq_true.mp r (absent true gs).length (List.mem_range.mpr (by omega))
  have a := (combined ok).1
  have b : (Lane.loaded true gs).length ≤ 6 := saturationCap ok.1 fr true
  rw [noneAt,k,Bool.not_true,Bool.false_or] at v
  have w := List.all_eq_true.mp v (active gs).length (List.mem_range.mpr (by omega))
  have u := List.all_eq_true.mp w (Lane.loaded true gs).length (List.mem_range.mpr (by omega))
  rw [necessary ok fr n l,Bool.not_true] at u
  contradiction

#print axioms MC.Ten.ceiling
end MC.Ten
