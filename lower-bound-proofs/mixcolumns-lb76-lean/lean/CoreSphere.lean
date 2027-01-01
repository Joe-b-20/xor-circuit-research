import CoreWeight
namespace MC.SixBall
open MC.Short MC.Ten MC.Distance
set_option maxHeartbeats 4300000
noncomputable section
open Classical
variable {e x y z : Mask}
def rest (e x : Mask) := mix x ^^^ e
def Small (e x : Mask) := wt x + wt (rest e x) ≤ 6

theorem readSmall (p : Shows e x 6) : ∃ a, Small e a ∧ x = stamp a := by
  obtain ⟨a,b,rfl,v,rfl⟩ := p
  exact ⟨a,by simpa [Small,rest,← BitVec.xor_assoc] using v,rfl⟩

theorem restAdd (e x y : Mask) : mix (x ^^^ y) = rest e x ^^^ rest e y := by
  rw [mixAdd,rest,rest];bv_decide

theorem tightPair (a : Small e x) (b : Small e y) (d : stamp x ≠ stamp y) :
    wt (x ^^^ y) + wt (mix (x ^^^ y)) ≤ 12 ∧
    wt x + wt (rest e x) = 6 ∧ x &&& y = 0 ∧ rest e x &&& rest e y = 0 := by
  have sum := sub x y
  have s := sub (rest e x) (rest e y)
  have n : 12 ≤ wt (x ^^^ y) + wt (mix (x ^^^ y)) := by
    apply Nat.le_of_not_gt
    intro l
    have t := tiny (x:=x ^^^ y) (y:=mix (x ^^^ y)) (by rw [BitVec.xor_self];rfl) l
    have v := stampAdd x y
    rw [stamp,t] at v
    bv_decide
  unfold Small at a b
  rw [restAdd e] at n ⊢
  exact ⟨by omega,by omega,disjoint _ _ (by omega),disjoint _ _ (by omega)⟩

theorem intersection (a : Small e x) (b : Small e y) (c : Small e z)
    (d : stamp x ≠ stamp y) (f : stamp x ≠ stamp z) (r : stamp y ≠ stamp z) :
    ((x ^^^ y) &&& (x ^^^ z),mix (x ^^^ y) &&& mix (x ^^^ z)) = (x,rest e x) := by
  obtain ⟨_,_,i,j⟩ := tightPair a b d
  obtain ⟨_,_,m,n⟩ := tightPair a c f
  obtain ⟨_,_,p,q⟩ := tightPair b c r
  rw [restAdd e x y,restAdd e x z]
  apply Prod.ext <;> dsimp only <;> bv_decide
end
#print axioms MC.SixBall.intersection
end MC.SixBall
