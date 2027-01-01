import ReadSlots
import StarBound
namespace MC.Distance
open MC.Short MC.Sharing
open MC.Mark (dot dotAdd)
open MC.FourTerm (packBits packInj packSize)
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

theorem packed : (List.range (2^8)).all (fun i => packBits (coordinates.map (dot i)) == i) = true := by
  native_decide
attribute [local irreducible] MC.Mark.dot

theorem costEight (U : Word) (property : ∀ f : Test, Additive f → Zero f U → Zero f coordinates) :
    8 ≤ U.length := by

  let code := fun i => packBits (U.map (dot i))
  have fit : ∀ i ∈ List.range (2^8), code i ∈ List.range (2^U.length) := by
    intro i _
    apply List.mem_range.mpr
    simpa only [List.length_map] using packSize (U.map (dot i))
  have sep : ∀ i ∈ List.range (2^8), ∀ j ∈ List.range (2^8),
      code i = code j → i = j := by
    intro i hi j hj e
    have p : U.map (dot i) = U.map (dot j) := packInj (by simp) e
    let f := fun x => dot i x ^^ dot j x
    have ad : Additive f := by
      intro a b
      unfold f
      rw [dotAdd i a b,dotAdd j a b]
      simp only [Bool.xor_assoc];rw [Bool.xor_left_comm (dot i b)]
    have z : Zero f U := fun x h => by
      unfold f;rw [List.map_inj_left.mp p _ h,Bool.xor_self]
    have same : coordinates.map (dot i) = coordinates.map (dot j) := by
      apply List.map_congr_left
      intro v m
      have d := property f ad z v m
      unfold f at d
      exact Bool.xor_right_inj.mp (d.trans (Bool.xor_self _).symm) |>.symm
    have h := List.all_eq_true.mp packed
    exact (beq_iff_eq.mp (h i hi)).symm.trans ((congrArg packBits same).trans (beq_iff_eq.mp (h j hj)))
  have b := RankLoss.fit code List.nodup_range fit sep
  rw [List.length_range,List.length_range] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b

theorem six {S : Word} (h : ShortSystem true S) : 6 ≤ S.length := by
  by_cases l : S.length ≤ 5
  · obtain ⟨L,s,v,b,c⟩ := basis S pool (List.Subset.refl _)
    have d := seven v b s
    have a := costEight (L.map Prod.snd) (by
      intro f ad z
      exact vanish h l ad (c f ad (fun _ m => z _ (List.mem_map.mpr ⟨_,m,rfl⟩))))
    rw [List.length_map] at a
    omega
  omega

theorem spent {gs : List Gate} (w : wellFormed gs) (o : core true ⊆ wires gs) :
    6 ≤ spend true gs := by
  obtain ⟨S,l,h⟩ := circuit_cover w o
  exact Nat.le_trans (six h) l
#print axioms MC.Distance.six
#print axioms MC.Distance.spent
end MC.Distance
