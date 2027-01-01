import DualSupport
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse MC.Lane
set_option maxHeartbeats 3700000
set_option maxRecDepth 6000
variable {t : Bool} {F T : List Gate} {U : Word} {h z : Mask}

private theorem singles {L : Packet} {A B C : Word} (v : L.Perm [A,B,C])
    (r : responds t L z) :
    test3 t A B C z = true ∨ test3 t B C A z = true ∨ test3 t C A B z = true := by
  have u : signal t A z ≠ signal t B z ∨ signal t A z ≠ signal t C z := by
    obtain ⟨x,i,q⟩ := List.any_eq_true.mp r
    obtain ⟨y,j,s⟩ := List.any_eq_true.mp q
    apply Classical.byContradiction
    intro no
    simp only [not_or,ne_eq,Classical.not_not] at no
    have eq (w : Word) (m : w ∈ L) : signal t w z = signal t A z := by
      have b := v.mem_iff.mp m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at b
      rcases b with rfl|rfl|rfl
      · rfl
      · exact no.1.symm
      · exact no.2.symm
    rw [test2,eq x i,eq y j,Bool.xor_self] at s
    exact Bool.false_ne_true s
  unfold test3 test2
  revert u
  cases signal t A z <;> cases signal t B z <;> cases signal t C z <;> decide

theorem light (p : Duality t F T U) (a : Rich t F h)
    (s : responds t (bucket t h) z) : weight (!t) T z ≤ 2 := by
  obtain ⟨_,_,_,v,x,y,w⟩ := three p a
  rcases singles v s with r|r|r
  · exact Nat.le_trans (cap p r) (Nat.le_of_eq x)
  · exact Nat.le_trans (cap p r) (Nat.le_of_eq y)
  · exact Nat.le_trans (cap p r) (Nat.le_of_eq w)

theorem degree (p : Duality t F T U) (a : Rich t F h) (b : z ∈ helpers (!t) T)
    (s : responds t (bucket t h) z) : 3 ≤ degreeAt T z ∧ degreeAt T z ≤ 4 := by
  have lo := List.count_pos_iff.mpr (p.used b)
  have hi := light p a s
  rw [p.count] at lo
  rw [weight,if_neg (helperOk b).1] at lo hi
  omega
#print axioms MC.Dual.degree
end MC.Dual
