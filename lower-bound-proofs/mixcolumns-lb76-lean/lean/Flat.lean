import Normalize
import SlotDistance
import Separate
namespace MC.Slices
open MC.Distance
set_option maxHeartbeats 30000000
set_option maxRecDepth 15000

def different (a b c d : Mask) :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ a ^^^ b ^^^ c ^^^ d ≠ 0

theorem impossible {a b c d v : Mask} (f : Four v a b c d)
    (h : different (stamp a) (stamp b) (stamp c) (stamp d)) : False := by
  have sep := f.1
  have habcd := fourLow f
  have hbcda := fourLow (cycle f)
  have hbacd := fourLow (flip f)
  have hcdab := fourLow (cycle (cycle f))
  have hcbda := fourLow (flip (cycle f))
  have hacdb := fourLow (cycle (flip f))
  have hdabc := fourLow (cycle (cycle (cycle f)))
  have hdcab := fourLow (flip (cycle (cycle f)))
  have hbdac := fourLow (cycle (flip (cycle f)))
  have hcdba := fourLow (cycle (cycle (flip f)))
  have hcadb := fourLow (flip (cycle (flip f)))
  have hadbc := fourLow (flip (cycle (cycle (cycle f))))
  have hcabd := fourLow (cycle (flip (cycle (cycle f))))
  have hdacb := fourLow (cycle (cycle (flip (cycle f))))
  have hdbac := fourLow (flip (cycle (flip (cycle f))))
  have hdcba := fourLow (flip (cycle (cycle (flip f))))
  have hdbca := fourLow (cycle (flip (cycle (cycle (cycle f)))))
  have habdc := fourLow (cycle (cycle (flip (cycle (cycle f)))))
  have hacbd := fourLow (flip (cycle (flip (cycle (cycle f)))))
  have hadcb := fourLow (flip (cycle (cycle (flip (cycle f)))))
  have hcbad := fourLow (cycle (flip (cycle (cycle (flip f)))))
  have hbcad := fourLow (cycle (cycle (flip (cycle (cycle (cycle f))))))
  have hbdca := fourLow (flip (cycle (flip (cycle (cycle (cycle f))))))
  have hbadc := fourLow (flip (cycle (cycle (flip (cycle (cycle f))))))
  clear f
  unfold different stamp tag label high top slice nib rot Disjoint at *
  unfold Mask at *
  bv_decide (config := {timeout := 300})

def light (v x : Mask) := wt x + wt (mix x ^^^ v) ≤ 6

theorem apart {x y v : Mask} (a : light v x) (b : light v y) (n : stamp x ≠ stamp y) :
    x &&& y = 0 ∧ (mix x ^^^ v) &&& (mix y ^^^ v) = 0 := by
  unfold light at a b
  have len : 12 ≤ wt (x ^^^ y) + wt ((mix x ^^^ v) ^^^ (mix y ^^^ v)) := by
    apply Nat.le_of_not_lt
    intro lt
    have eq : mix (x ^^^ y) ^^^ ((mix x ^^^ v) ^^^ (mix y ^^^ v)) = 0 := by
      rw [mixAdd];bv_decide
    have t := tiny eq lt
    have w : stamp x ^^^ stamp y = 0 := by rw [← stampAdd,stamp,t];rfl
    exact n ((BitVec.xor_right_inj _).mp (w.trans (show stamp x ^^^ stamp x = 0 by simp).symm)).symm
  have := sub x y
  have := sub (mix x ^^^ v) (mix y ^^^ v)
  constructor
  · apply Classical.byContradiction;intro nz;have := strict nz;omega
  · apply Classical.byContradiction;intro nz;have := strict nz;omega

theorem flat {a b c d v : Mask} (u : light v a) (w : light v b) (x : light v c) (y : light v d)
    (h : different (stamp a) (stamp b) (stamp c) (stamp d)) : False := by
  apply impossible (v := v) _ h
  obtain ⟨ab,ac,ad,bc,bd,cd,_⟩ := h
  obtain ⟨p,q⟩ := apart u w ab
  obtain ⟨r,s⟩ := apart u x ac
  obtain ⟨t,k⟩ := apart u y ad
  obtain ⟨l,m⟩ := apart w x bc
  obtain ⟨n,j⟩ := apart w y bd
  obtain ⟨g,i⟩ := apart x y cd
  refine ⟨⟨p,r,t,l,n,g⟩,⟨q,s,k,m,j,i⟩,?_⟩
  have bound (u v w x : Mask) : wt (u ^^^ v ^^^ w ^^^ x) ≤ wt u + wt v + wt w + wt x := by
    have := sub u v;have := sub (u ^^^ v) w;have := sub (u ^^^ v ^^^ w) x;omega
  have alpha := bound a b c d
  have beta := bound (mix a ^^^ v) (mix b ^^^ v) (mix c ^^^ v) (mix d ^^^ v)
  rw [show mix (a ^^^ b ^^^ c ^^^ d) =
      (mix a ^^^ v) ^^^ (mix b ^^^ v) ^^^ (mix c ^^^ v) ^^^ (mix d ^^^ v) by
      simp only [mixAdd];bv_decide]
  unfold light at *
  omega

#print axioms MC.Slices.flat
end MC.Slices
