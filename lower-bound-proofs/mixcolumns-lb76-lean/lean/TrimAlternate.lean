import ReduceTriangle
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Trim
variable {a b : Gate} {U V T S : Mask}

theorem stampLeads (p : Valid F) (l : Leads F x y) : stamp F x ≤ stamp F y := by
  induction l with
  | here => exact Nat.le_refl _
  | @via z g _ m s ih =>
    have k := stampEarly p.ok.1 p.fr m
    have j : stamp F z < stamp F (val g) := by
      rcases s with u|u <;> rw [u]
      · exact k.1
      exact k.2
    exact Nat.le_trans ih (Nat.le_of_lt j)

theorem sourceEarly (p : Valid F) (m : g ∈ F) (a : source F g x) :
    stamp F x < stamp F (val g) := by
  have k := stampEarly p.ok.1 p.fr m
  rcases a with l|r
  · exact Nat.lt_of_le_of_lt (stampLeads p l) k.1
  exact Nat.lt_of_le_of_lt (stampLeads p r) k.2

/-- No child value can equal an XOR of two strict ancestors of its parent.
    Both inputs of that alternate computation precede the parent. -/
theorem noAncestors (p : Timely F) (mg : g ∈ F) (mh : h ∈ F)
    (d : Flow.Child g h) (left : source F g X) (right : source F g Y)
    (e : val h = X ^^^ Y) : False := by
  have read (x : Mask) (u : source F g x) : source F h x := by
    have t := sourceRead .here u mg
    rcases d with a|a
    · exact .inl (a ▸ t)
    exact .inr (a ▸ t)
  have w : stamp F (val g) ≤ fee F h := by
    unfold fee
    rcases d with a|a <;> rw [a]
    · exact Nat.le_max_left _ _
    exact Nat.le_max_right _ _
  exact noEarlier (h:=(X,Y)) p mh e.symm ⟨read _ left,read _ right⟩
    (Nat.max_lt.mpr ⟨Nat.lt_of_lt_of_le (sourceEarly p.valid mg left) w,
      Nat.lt_of_lt_of_le (sourceEarly p.valid mg right) w⟩)

/-- Two partial sums cannot be combined and then stripped of the XOR
    of one argument from each sum. -/
theorem noFold (p : Timely F) (ma : a ∈ F) (mb : b ∈ F) (mg : g ∈ F) (mh : h ∈ F)
    (l : EitherGate a U T) (r : EitherGate b V S) (i : EitherGate g (val a) (val b))
    (o : EitherGate h (val g) (T ^^^ S)) : False := by
  apply noAncestors p mg mh o.left (i.includes (l.read ma)) (i.swap.includes (r.read mb))
  rw [o.result,i.result,l.result,r.result]
  bv_decide

end Trim
#print axioms Trim.noFold
#print axioms Trim.noAncestors
end
end MC.Cut.Strip.Fold.Triad.Core
