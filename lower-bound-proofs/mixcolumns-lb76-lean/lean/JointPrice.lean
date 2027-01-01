import JointRows
namespace MC.Cut.Strip.Joint
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
variable {I J : Word} {A B : Board} {D Q : List Gate} {j : Nat}
open Kind
-- The two-block price also applies after modifying the coefficient matrix.
theorem boardPrice (s : special j) (p : ∀ x ∈ I, Pure x) (q : Permits I J j)
    (b : Factor J (side (col j)) (col j) B D) :
    14 ≤ L first (book j I) + D.length + B.length := by
  have h := here s
  have g : Factor (J.map fun x => x &&& mask j) (side (col j))
      (lift (mask j) (col j)) (lift (mask j) B) D := by
    refine ⟨fun i => by rw [pullLift,pullLift,b.mat],?_,b.run,?_⟩
    · intro x m
      obtain ⟨r,u,rfl⟩ := List.mem_map.mp m
      obtain ⟨w,v,rfl⟩ := List.mem_map.mp u
      exact List.mem_map.mpr ⟨w.1,b.src (List.mem_map_of_mem (f:=Prod.fst) v),rfl⟩
    · rw [side,lift,List.map_map];exact b.out
  obtain ⟨C,E,f,n,t⟩ := unique g
  rw [lift,List.length_map] at t
  have a0 : req j = 14 ∧ ak j = first ∧ bk j = Kind.start ∧ freePos j = false := by
    rcases s with rfl|rfl <;> decide
  rw [← a0.1,show L first (book j I) = quota I j by
    rw [quota,a0.2.1,a0.2.2.1,src,a0.2.2.2,if_neg (by decide),(budgets _).2.2.1,Nat.add_zero]]
  let r := book j (E.map val ++ side (col j))
  have pure : ∀ x ∈ primary C, Pure x := fun x m => (allowedSource h q p (f.src m)).1
  have cv (i : Nat) (hi : i ∈ positions) : cover (src I i) r (tile i j C) := by
    intro x m
    obtain ⟨w,s,rfl⟩ := List.mem_map.mp m
    have l := (List.mem_filter.mp s).1
    refine ⟨?_,booked j (f.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
    unfold src;split
    · exact (show ∀ y : Nib, inside y 2047 by native_decide) _
    next off =>
      exact (allowedSource h q p (f.src (List.mem_map_of_mem (f:=Prod.fst) l))).2 i hi
        (Bool.eq_false_iff.mpr off)
  have bound (k : Kind) (i : Nat) (hi : i ∈ positions)
      (a : view i j (lift (mask j) (col j)) = target k) :
      due k ≤ (tile i j C).length + L k (src I i) + R k r := by
    have z : mat (tile i j C) = target k := by
      rw [see,←a];unfold view;rw [f.mat,f.mat,f.mat,f.mat]
    rw [Nat.add_assoc]
    exact sound (verified k) (growing k) z (nonzero _ _ _) (distinct hi n pure) (cv _ hi)
  obtain ⟨m,w,_⟩ := access _ h
  obtain ⟨a,b,u⟩ := relation _ h
  have v := bound (ak j) j h (m.trans a.symm)
  have price : R (ak j) r + R (bk j) r ≤ E.length := by
    have k := charges f.run j
    rw [(facts _ h).2.2.2.1,Nat.add_zero] at k
    exact Nat.le_trans (pairCost j h r) k
  have count := sparse h pure
  unfold uses lanes at count
  unfold req quota
  simp only [List.map_cons,List.sum_cons] at count
  split
  · omega
  next neq =>
    have y := bound (bk j) _ (u neq) ((w neq).trans (b neq).symm)
    omega

end MC.Cut.Strip.Joint
