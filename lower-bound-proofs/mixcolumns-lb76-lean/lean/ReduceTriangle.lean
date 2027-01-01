import TrimTime
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}

namespace EitherGate
theorem swap (q : EitherGate g x y) : EitherGate g y x := q.symm

theorem left (q : EitherGate g x y) : x = g.1 ∨ x = g.2 :=
  q.elim (fun h => .inl h.1.symm) (fun h => .inr h.2.symm)

theorem result (q : EitherGate g x y) : val g = x ^^^ y := by
  unfold val
  rcases q with q|q
  · rw [q.1,q.2]
  rw [q.1,q.2,BitVec.xor_comm]

theorem read (q : EitherGate g x y) (m : g ∈ F) : Leads F x (val g) :=
  .via .here m q.left

theorem includes (q : EitherGate g x y) (v : Leads F z x) : Trim.source F g z :=
  q.left.elim (fun t => .inl (t ▸ v)) (fun t => .inr (t ▸ v))

theorem earlier (q : EitherGate g x y) (p : Valid F) (m : g ∈ F) :
    Trim.stamp F x < Trim.stamp F (val g) := by
  have z := Trim.stampEarly p.ok.1 p.fr m
  rcases q.left with t|t <;> rw [t]
  · exact z.1
  exact z.2

theorem bound (q : EitherGate g x y) (F : List Gate) :
    Trim.stamp F x ≤ Trim.fee F g := by
  unfold Trim.fee
  rcases q.left with t|t <;> rw [t]
  · exact Nat.le_max_left _ _
  exact Nat.le_max_right _ _
end EitherGate

namespace Trim

variable {a b : Gate} {u v t : Mask}

/-- Cancel the common parent of two siblings. The new arguments are
    both older than their corresponding old ones. -/
theorem noTriangle (p : Timely F) (ma : a ∈ F) (mb : b ∈ F) (mg : g ∈ F)
    (l : EitherGate a u t) (r : EitherGate b v t) (d : EitherGate g (val a) (val b)) : False := by
  apply noEarlier (h:=(u,v)) p mg _ ⟨d.includes (l.read ma),d.swap.includes (r.read mb)⟩
  · have i := Nat.lt_of_lt_of_le (l.earlier p.valid ma) (d.bound F)
    have j := Nat.lt_of_lt_of_le (r.earlier p.valid mb) (d.swap.bound F)
    exact Nat.max_lt.mpr ⟨i,j⟩
  rw [d.result,l.result,r.result]
  change u ^^^ v = (u ^^^ t) ^^^ (v ^^^ t)
  bv_decide

/-- The repeated wire cancels after two consecutive gates. Both
    replacement arguments are older than the later parent. -/
theorem noUndo (p : Timely F) (ma : a ∈ F) (mb : b ∈ F) (mg : g ∈ F)
    (l : EitherGate a u t) (r : EitherGate b (val a) v) (d : EitherGate g (val b) t) : False := by
  have z := followPath (l.read ma) (r.read mb)
  apply noEarlier (h:=(u,v)) p mg _ ⟨d.includes z,d.includes (r.swap.read mb)⟩
  · have i := Nat.lt_trans (l.earlier p.valid ma) (r.earlier p.valid mb)
    have j := r.swap.earlier p.valid mb
    exact Nat.max_lt.mpr ⟨Nat.lt_of_lt_of_le i (d.bound F),Nat.lt_of_lt_of_le j (d.bound F)⟩
  rw [d.result,r.result,l.result]
  change u ^^^ v = ((u ^^^ t) ^^^ v) ^^^ t
  bv_decide

theorem toReduced (p : Timely F) : Reduced F :=
  ⟨p.toLeast,fun _ m _ t _ s _ _ _ => noTriangle p m t s,
    fun _ m _ t _ s _ _ _ => noUndo p m t s⟩

end Trim

theorem reduced (h : Computes G) : ∃ F, Reduced F ∧ F.length ≤ G.length := by
  obtain ⟨F,p,m⟩ := Trim.timely h
  exact ⟨F,Trim.toReduced p,m⟩
#print axioms reduced
end
end MC.Cut.Strip.Fold.Triad.Core
