import Moments
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 4000000
variable {F T gs : List Gate} {t : Bool} {e a : Int}

def ordinaryBound (t : Bool) (L : List Gate) :=
  incidenceRank t L ≤ Y L + HH t L + 3*((absent t L).length : Int) - (if t then 4 else 8)
def jointBound (L : List Gate) :=
  coupledRank false L ≤ 3*(Y L + HH false L) + 6*((absent false L).length : Int) - 24

private theorem smallQ {q : Nat} {s : Int} (l : 5 ≤ s) (u : s ≤ 7) (k : (q : Int) ≤ s) :
    q = 7 ∨ 256 + 12*(s-q) + 3*(q : Int) + 2*pairCost q < 12*(22+s) := by
  have z : ∀ i ∈ List.range 7, 2*pairCost i < 8+9*(i : Int) := by decide +kernel
  by_cases v : q = 7
  · exact .inl v
  have := z q (List.mem_range.mpr (by omega))
  right;omega

theorem frontLower (ok : Run false F) (fr : Fresh F) (n : F.length = 74)
    (u : score false F ≤ 7) (rank : repeatRank false F ≤ 20)
    (ordinary : ordinaryBound false F) (jointly : jointBound F) :
    X F ≤ 21 + score false F := by
  have a : 5 ≤ score false F := scoreBound ok fr
  have b := (stage ok fr n).1
  have c := (labelCounts ok.1 fr false).2
  have d := helpCount ok fr
  have z : 0 ≤ HH false F := by unfold HH;omega
  have y := Y_range F
  obtain ⟨_,k,l⟩ := rankPrices ok fr (by omega)
  simp only [ordinaryBound,Bool.false_eq_true,if_false] at ordinary
  unfold jointBound at jointly
  rcases smallQ a u b with v|v
  · have w := l (by omega)
    have p : pairCost (absent false F).length = 42 := by rw [v];rfl
    omega
  omega

theorem transposedLimit (ok : Run true T) (fr : Fresh T) (n : T.length = 74)
    (s : score true T = 6) (ordinary : ordinaryBound true T) : X T ≤ 28 := by
  have b := (stage ok fr n).1
  have c := (labelCounts ok.1 fr true).2
  have d := helpCount ok fr
  have y := Y_range T
  have k := (rankPrices ok fr (by omega)).1
  simp only [ordinaryBound,if_true] at ordinary
  by_cases z : (absent true T).length = 0
  · have := noAbsent ok fr z
    have v := (incidence ok fr).1
    rw [z] at v
    omega
  have prop : ∀ i ∈ List.range 7, i ≠ 0 → pairCost i ≤ 6*(i : Int)-6 := by decide +kernel
  have := prop (absent true T).length (List.mem_range.mpr (by omega)) z
  omega

theorem obstruction (h : Stable F T e a) (n : F.length = 74)
    (rank : repeatRank false F ≤ 20)
    (ordinary : ordinaryBound false F) (jointly : jointBound F) :
    score true T = 6 ∧ X T = 29 ∧ ¬ordinaryBound true T := by
  have ff := freshLeast h.forward h.minimum
  have ft := freshLeast h.dual (h.sameLength.symm ▸ h.minimum)
  obtain ⟨c,u,_⟩ := corner (h.constraints n)
  obtain ⟨s,r,_⟩ := c (frontLower h.forward ff n u rank ordinary jointly)
  exact ⟨s,r,fun p => by
    have := transposedLimit h.dual ft (h.sameLength.trans n) s p
    omega⟩

/-- A conditional lower bound. All three structural premises are explicit. -/
theorem conditional75
    (repeatF : ∀ L, Run false L → Fresh L → L.length = 74 → repeatRank false L ≤ 20)
    (front : ∀ L, Run false L → Fresh L → L.length = 74 → score false L ≤ 7 →
      ordinaryBound false L ∧ jointBound L)
    (back : ∀ L, Run true L → Fresh L → L.length = 74 → score true L = 6 → X L = 29 →
      ordinaryBound true L)
    (hc : Computes gs) : 75 ≤ gs.length := by
  by_cases n : gs.length ≤ 74
  · obtain ⟨F,T,e,a,h,l,_⟩ := reduction74 hc n
    have f := freshLeast h.forward h.minimum
    have w := freshLeast h.dual (h.sameLength.symm ▸ h.minimum)
    obtain ⟨p,q⟩ := front F h.forward f l (corner (h.constraints l)).2.1
    obtain ⟨s,x,k⟩ := obstruction h l (repeatF F h.forward f l) p q
    exact False.elim (k (back T h.dual w (h.sameLength.trans l) s x))
  omega

#print axioms MC.Reverse.conditional75
end MC.Reverse
