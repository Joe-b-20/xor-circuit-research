import RankBoard
namespace MC.Cut.Strip.RankEdit
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums included)
open Joint Kind
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
variable {j i t : Nat} {I J K L : Word} {A B : Board} {G D Q : List Gate}
variable {ρ : Mask → Mask} {x : Mask}
theorem trimDistorted (e : ∀ x ∈ primary (col j), (x ^^^ ρ x) &&& mask j = 0) (wf : containsAll J Q) (out : ∀ x ∈ primary (col j), ρ x ∈ Q.map val ++ J) :
    ∃ B D, Factor (J.map fun x => x &&& mask j) (side (col j)) (lift (mask j) (col j)) B D ∧
      (primary B).Nodup ∧ D.length + B.length ≤ Q.length + 4 := by
  obtain ⟨A,E,f,_,d⟩ := changedFactor wf out
  have k : lift (mask j) (distort ρ (col j)) = lift (mask j) (col j) := by
    rw [lift,distort,List.map_map,lift]
    apply List.map_congr_left;intro p m
    have r := e _ (List.mem_map_of_mem (f:=Prod.fst) m)
    change (ρ p.1 &&& mask j,p.2) = (p.1 &&& mask j,p.2)
    exact Prod.ext (by bv_decide) rfl
  have g : Factor (J.map fun x => x &&& mask j) (side (col j))
      (lift (mask j) (col j)) (lift (mask j) A) E := by
    refine ⟨fun i => by rw [← k,pullLift,pullLift,f.mat],?_,f.run,?_⟩
    · intro x m
      obtain ⟨p,u,rfl⟩ := List.mem_map.mp m
      obtain ⟨w,v,rfl⟩ := List.mem_map.mp u
      exact List.mem_map.mpr ⟨w.1,f.src (List.mem_map_of_mem (f:=Prod.fst) v),rfl⟩
    · rw [side,lift,List.map_map];exact f.out
  obtain ⟨B,D,h,n,b⟩ := unique g
  rw [lift,List.length_map] at b
  exact ⟨B,D,h,n,by omega⟩

theorem projectedColumn (e : ∀ x ∈ primary (col j), (x ^^^ ρ x) &&& mask j = 0) (h : j ∈ positions) (p : ∀ x ∈ I, Pure x) (q : Permits I J j)
    (wf : containsAll J Q) (out : ∀ x ∈ primary (col j), ρ x ∈ Q.map val ++ J) :
    req j ≤ quota I j + Q.length + 4 := by
  obtain ⟨C,E,f,n,t⟩ := trimDistorted e wf out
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
      (a : MC.Cut.view i j (lift (mask j) (col j)) = target k) :
      due k ≤ (tile i j C).length + L k (src I i) + R k r := by
    have z : mat (tile i j C) = target k := by
      rw [see,←a];unfold MC.Cut.view;rw [f.mat,f.mat,f.mat,f.mat]
    rw [Nat.add_assoc]
    exact sound (verified k) (growing k) z (MC.Cut.nonzero _ _ _) (distinct hi n pure) (cv _ hi)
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

theorem high (h : j ∈ positions) (d : dropHigh j)
    (p : ∀ x ∈ I, Pure x) (q : Permits I J j)
    (e : ∀ x ∈ primary (col j), (x ^^^ ρ x) &&& mask j = 0)
    (wf : containsAll J Q) (out : ∀ x ∈ primary (col j), ρ x ∈ Q.map val ++ J) :
    billAt j ≤ feeAt I j + Q.length + 4 := by
  have a := projectedColumn e h p q wf out
  obtain ⟨b,c,m,k,l⟩ := (show ∀ i ∈ positions, dropHigh i →
    req i = 14 ∧ ak i = first ∧ bk i = Kind.start ∧ freePos i = false ∧ freePos (prev i) by
      native_decide) _ h d
  rw [b,quota,c,m,src,k,if_neg (by decide),(budgets (src I (prev j))).2.2.1] at a
  rw [billAt,if_pos d,feeAt,if_pos d,if_pos l,(budgets (book (prev j) I)).2.2.1]
  exact a

end MC.Cut.Strip.RankEdit
