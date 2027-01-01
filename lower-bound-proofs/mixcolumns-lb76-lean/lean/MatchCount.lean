import Matching
import Pressure75
namespace MC.Matching
open MC.Short MC.Sharing MC.Reverse MC.Reverse.G75
set_option maxHeartbeats 3000000

variable {t : Bool} {gs F T : List Gate} {U V : Word} {x : Mask} {e a : Int}

theorem allPressure (t : Bool) (gs : List Gate) :
    pressure t (core t).contains gs = pressure t allB gs := by
  have flags : Reverse.flag t (core t).contains = Reverse.flag t allB := by
    funext x
    by_cases i : x ∈ core t
    · simp [Reverse.flag,allB,i]
    cases hx : oddMask x <;> by_cases b : x ∈ Sharing.pairs (core t) <;> simp [Reverse.flag,allB,i,kind,hx,b] <;> rfl
  unfold pressure press fBank
  have ex : Reverse.excess t (core t).contains = Reverse.excess t allB := by
    funext g;unfold Reverse.excess;rw [flags]
  rw [ex,flags]

theorem volume (ok : Run t gs) (fr : Fresh gs) :
    visits (gs.flatMap eqn) (core t) = (gs.length : Int) + X gs - score t gs := by
  have n := (endpoints t).2.2.2.2.2.2.1
  have a := subsetPressure ok fr n (List.Subset.refl _)
  have len : (core t).length = 64 := by cases t <;> rfl
  rw [allPressure,totalUses ok fr,len] at a
  omega

def jointDegree (F T : List Gate) (p : Mask × Mask) := degreeAt F p.1 + degreeAt T p.2
def lost (F T : List Gate) (p : Mask × Mask) := jointDegree F T p - 3

theorem sumOver (F T : List Gate) (L : Board) :
    (((L.map (jointDegree F T)).sum) : Int) =
      visits (F.flatMap eqn) (primary L) + visits (T.flatMap eqn) (side L) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons,visits,primary,side,jointDegree,degreeAt] at ih ⊢
    omega

theorem sumBoth (h : Stable F T e a) :
    (((boundaryPairs.map (jointDegree F T)).sum) : Int) =
      2*(F.length : Int) + X F - score false F + X T - score true T := by
  have i := volume h.forward (freshLeast h.forward h.minimum)
  have j := volume h.dual (freshLeast h.dual (h.sameLength.symm ▸ h.minimum))
  rw [sumOver,data.1,data.2.1,i]
  change visits _ (inputs ++ rows true) = _ at j
  have app (A B : List Int) : (A ++ B).sum = A.sum + B.sum := by
    induction A with
    | nil => simp
    | cons z A ih => simp [ih,Int.add_assoc]
  simp only [visits,List.map_append,app] at j ⊢
  have := h.sameLength
  omega

theorem balance (h : Stable F T e a) :
    (((boundaryPairs.map (lost F T)).sum) : Int) =
      2*(F.length : Int) + X F - score false F + X T - score true T - 192 := by
  have aux (L : Board) (s : L ⊆ boundaryPairs) :
      (L.map (lost F T)).sum + 3*L.length = (L.map (jointDegree F T)).sum := by
    induction L with
    | nil => simp
    | cons p L ih =>
      obtain ⟨m,u⟩ := List.cons_subset.mp s
      specialize ih u
      have j : 3 ≤ jointDegree F T p := (pairing h m).2.2
      have k : lost F T p + 3 = jointDegree F T p := Nat.sub_add_cancel j
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have b := aux boundaryPairs (List.Subset.refl _)
  rw [data.2.2.1] at b
  have := sumBoth h
  omega

theorem exactSlack (h : Stable F T e a) (n : F.length = 75) :
    (((boundaryPairs.map (lost F T)).sum) : Int) = slack (shape F T) := by
  rw [balance h,n]
  simp only [slack,shape];omega

#print axioms MC.Matching.exactSlack
end MC.Matching
