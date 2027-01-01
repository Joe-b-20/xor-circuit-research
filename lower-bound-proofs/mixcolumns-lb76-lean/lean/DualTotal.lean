import DualSites
import DualIsolation
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse MC.Lane
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {F T : List Gate} {e a : Int}

theorem offset (p : Stable F T e a) (j : Nat) (v : j < 7) :
    pop false F (j+1) + pop true T j ≤ 3 ∨
    (pop false F j = 0 ∧ pop true T (j+1) = 0) := by
  obtain ⟨_,_,f,t⟩ := paired p
  obtain ⟨u,b⟩ := perPosition f (j+1)
  obtain ⟨w,c⟩ := perPosition t j
  by_cases y : pop false F (j+1) + pop true T j ≤ 3
  · exact .inl y
  obtain ⟨h,k,s,o⟩ := b (by omega)
  obtain ⟨l,m,d,q⟩ := c (by omega)
  have i : linked (site false h) (site true l) := by
    rw [o,q,linked,Nat.mod_eq_of_lt (by omega : j+1 < 8)]
    simp
  obtain ⟨r,z⟩ := isolated p s d i (by omega)
  rw [o] at z
  rw [q] at r
  exact .inr ⟨missing r,missing z⟩

private theorem chain (a b c d e f : Nat)
    (ca : a ≤ 2) (cb : b ≤ 2) (cc : c ≤ 2) (cd : d ≤ 2) (ce : e ≤ 2) (cf : f ≤ 2)
    (x : b+a ≤ 3 ∨ c = 0) (y : d+c ≤ 3 ∨ b = 0 ∧ e = 0)
    (z : f+e ≤ 3 ∨ d = 0) : a+b+c+d+e+f ≤ 9 := by omega

/-- Number of full helpers in the two selected programs together.
There is no size or boundary overflow premise. -/
theorem joint (p : Stable F T e a) :
    (rich false F).length + (rich true T).length ≤ 20 := by
  obtain ⟨_,_,f,t⟩ := paired p
  have l (i) := (perPosition f i).1
  have r (i) := (perPosition t i).1
  have a := chain _ _ _ _ _ _ (r 4) (l 5) (r 5) (l 6) (r 6) (l 7)
    ((offset p 4 (by decide)).imp_right (fun g => g.2)) (offset p 5 (by decide))
    ((offset p 6 (by decide)).imp_right (fun g => g.1))
  have b := offset p 1 (by decide)
  change pop false F 2 + pop true T 1 ≤ 3 ∨ pop false F 1 = 0 ∧ pop true T 2 = 0 at b
  have l2 := l 2
  have r1 := r 1
  have r2 := r 2
  have c : pop false F 2 + pop true T 1 + pop true T 2 ≤ 5 := by omega
  have u := l 0
  have v := r 0
  have w := r 3
  rw [← sumPop f,← sumPop t]
  simp only [sites,if_true,Bool.false_eq_true,if_false,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil]
  omega

theorem jointStat (p : Stable F T e a) : stat false F isFull + stat true T isFull ≤ 20 := by
  rw [← richSize,← richSize]
  have := joint p
  omega
#print axioms MC.Dual.joint
end MC.Dual
