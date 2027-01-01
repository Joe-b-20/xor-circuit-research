import CorePlane
import CoreSphere
import CoreIn
namespace MC.SixBall
open MC.Reverse MC.Short MC.Ten MC.Distance MC.Sharing MC.Innovations
set_option maxHeartbeats 6500000
set_option maxRecDepth 9500
noncomputable section
open Classical
variable {e x y z w a b c d : Mask}

theorem listedDiff (p : Small e x) (q : Small e y) (n : stamp x ≠ stamp y) :
    pack (x ^^^ y) ∈ catalog.map pack :=
  List.mem_map.mpr ⟨_,member _ (tightPair p q n).1 (by rw [stampAdd];bv_decide),rfl⟩

theorem four (p : Shows e a 6) (q : Shows e b 6) (r : Shows e c 6) (s : Shows e d 6)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    a ^^^ b ^^^ c = d := by
  obtain ⟨x,m,rfl⟩ := readSmall p
  obtain ⟨y,n,rfl⟩ := readSmall q
  obtain ⟨z,u,rfl⟩ := readSmall r
  obtain ⟨w,v,rfl⟩ := readSmall s
  have t := List.all_eq_true.mp (List.all_eq_true.mp planeOK _ (listedDiff m n ab)) _ (listedDiff m u ac)
  have h : part (pack (x ^^^ y)) (pack (x ^^^ z)) = (x,rest e x) := intersection m n u ab ac bc
  have k : part (pack (x ^^^ y)) (pack (x ^^^ w)) = (x,rest e x) := intersection m n v ab ad bd
  have l : part (pack (x ^^^ z)) (pack (x ^^^ w)) = (x,rest e x) := intersection m u v ac ad cd
  have f : size (x,rest e x) = 6 := (tightPair m n ab).2.1
  have g (u) : (pack (x ^^^ u)).2.2 = stamp x ^^^ stamp u := stampAdd _ _
  have j : (pack (x ^^^ y)).2.2 ≠ (pack (x ^^^ z)).2.2 := by rw [g,g];bv_decide
  simp only [h,f,beq_eq_false_iff_ne.mpr j,bne_self_eq_false,Bool.false_or] at t
  have T := List.all_eq_true.mp t _ (listedDiff m v ad)
  simp only [k,l,bne_self_eq_false,Bool.false_or,Bool.or_eq_true,beq_iff_eq,g] at T
  bv_decide

/-- The six-term descriptions of any fixed mask lie in a single affine
plane of projected values, including descriptions with cancellations. -/
theorem plane (p : Shows e a 6) :
    ∃ L : Word, L.length = 2 ∧ ∀ b, Shows e b 6 → b ^^^ a ∈ sums L := by
  by_cases k : ∃ b, Shows e b 6 ∧ b ≠ a
  · obtain ⟨b,q,ba⟩ := k
    by_cases l : ∃ c, Shows e c 6 ∧ c ≠ a ∧ c ≠ b
    · obtain ⟨c,r,ca,cb⟩ := l
      let L : Word := [b ^^^ a,c ^^^ a]
      have m : b ^^^ a ∈ sums L := memberSum (by simp [L])
      have n : c ^^^ a ∈ sums L := memberSum (by simp [L])
      refine ⟨L,rfl,?_⟩
      intro d s
      by_cases da : d = a
      · rw [da,BitVec.xor_self];exact zero _
      by_cases db : d = b
      · exact db.symm ▸ m
      by_cases dc : d = c
      · exact dc.symm ▸ n
      have t := four p q r s ba.symm ca.symm (Ne.symm da) cb.symm (Ne.symm db) (Ne.symm dc)
      rw [show d ^^^ a = (b ^^^ a) ^^^ (c ^^^ a) by bv_decide]
      exact add m n
    refine ⟨[b ^^^ a,0],rfl,?_⟩
    intro c r
    by_cases t : c = a
    · rw [t,BitVec.xor_self];exact zero _
    have u : c = b := Classical.byContradiction fun v => l ⟨c,r,t,v⟩
    rw [u];exact memberSum (by simp)
  refine ⟨[0,0],rfl,?_⟩
  intro b q
  have t : b = a := Classical.byContradiction fun v => k ⟨b,q,v⟩
  rw [t,BitVec.xor_self];exact zero _
end
#print axioms MC.SixBall.plane
end MC.SixBall
