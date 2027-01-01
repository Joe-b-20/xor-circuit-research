import PairLift
import PairRate
namespace MC.Cut.Strip.RankEdit.Pair
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Kind
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G Q D : List Gate} {g : Gate} {X Y x y : Mask} {i j t w : Nat}
variable {A B : Board} {ρ : Mask → Mask} {I J : Word} {u v : Nib} {P : Bundle.Plan}

variable {U : Nat → Nib}
def taxes (j : Nat) (U : Nat → Nib) :=
  off (if dropHigh j then first else diag) (U j) +
  off (if freePos (prev j) then Kind.start else step) (U (prev j)) +
  (if j = 3 then hit (U 7) else 0)

theorem low (h : j ∈ positions) (m : ¬dropHigh j)
    (pure : ∀ x ∈ I, Pure x) (wf : containsAll I Q)
    (out : ∀ x ∈ primary (col j), ρ x ∈ Q.map val ++ I)
    (err : ∀ t ∈ positions, Err ρ j t (U t))
    (src : ∀ t ∈ positions, MC.Cut.inside (U t) (book t I)) :
    billAt j ≤ feeAt I j + Q.length + 4 + taxes j U := by
  obtain ⟨B,D,f,d,n⟩ := changedFactor wf out
  have p := fun x u => pure x (f.src u)
  let r := book j (D.map val ++ side (col j))
  have cv (i : Nat) : cover (book i I) r (tile i j B) := by
    intro t u
    obtain ⟨w,s,rfl⟩ := List.mem_map.mp u
    have l := (List.mem_filter.mp s).1
    exact ⟨booked i (f.src (List.mem_map_of_mem (f:=Prod.fst) l)),
      booked j (f.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
  obtain ⟨a,b,c,z,_,s⟩ := facts j h
  have pos := s (prev j) (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨_,k1⟩ := bare B j j f.mat (err _ h)
  obtain ⟨_,k2⟩ := bare B (prev j) j f.mat (err _ pos)
  rw [a] at k1;rw [b] at k2
  have u := lower h d p (cv j) diag k1 (src _ h)
  have v := lower pos d p (cv _) step k2 (src _ pos)
  have q : R step r + R diag r ≤ D.length := by
    have l := charges f.run j
    rw [z,Nat.add_zero] at l
    exact Nat.le_trans (budgets r).2.2.2.2.1 l
  have l : ¬freePos (prev j) :=
    (show ∀ i ∈ positions, ¬dropHigh i → ¬freePos (prev i) by native_decide) _ h m
  have y := sparse h p
  simp only [due] at u v
  simp only [billAt,feeAt,taxes,if_neg m,if_neg l,needed]
  unfold uses lanes at y
  by_cases e : MC.Cut.extra j
  · have r3 := (show ∀ i ∈ positions, ¬dropHigh i → MC.Cut.extra i → i = 3 by native_decide) _ h m e
    obtain ⟨_,k3⟩ := bare B 7 j f.mat (err _ (by decide))
    rw [c e] at k3
    have w := hub (by decide : 7 ∈ positions) d p (cv 7) k3
    simp only [if_pos e,if_pos r3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at y ⊢
    omega
  simp only [if_neg e,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at y ⊢
  omega

theorem upper (h : j ∈ positions) (m : dropHigh j)
    (pure : ∀ x ∈ I, Pure x) (q : Permits I J j) (wf : containsAll J Q)
    (out : ∀ x ∈ primary (col j), ρ x ∈ Q.map val ++ J)
    (err : ∀ t ∈ positions, Err ρ j t (U t))
    (src0 : ∀ t ∈ positions, MC.Cut.inside (U t) (book t I)) :
    billAt j ≤ feeAt I j + Q.length + 4 + taxes j U := by
  obtain ⟨B,D,f,d,n⟩ := trimAny wf out
  let r := book j (D.map val ++ side (col j))
  have p : ∀ x ∈ primary B, Pure x := fun _ a => (allowedSource h q pure (f.src a)).1
  have cv (i : Nat) (s : i ∈ positions) : cover (src I i) r (tile i j B) := by
    intro t u
    obtain ⟨w,o,rfl⟩ := List.mem_map.mp u
    have l := (List.mem_filter.mp o).1
    refine ⟨?_,booked j (f.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
    unfold src;split
    · exact (show ∀ y : Nib, MC.Cut.inside y 2047 by native_decide) _
    next x => exact (allowedSource h q pure (f.src (List.mem_map_of_mem (f:=Prod.fst) l))).2 i s (Bool.eq_false_iff.mpr x)
  have inc (i) (s : i ∈ positions) : MC.Cut.inside (U i) (src I i) := by
    unfold src;split
    · exact (show ∀ y : Nib, MC.Cut.inside y 2047 by native_decide) _
    exact src0 i s
  obtain ⟨a,b,_,z,_,s⟩ := facts j h
  have pos := s (prev j) (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨_,k1⟩ := afterLift h m (.inl rfl) f.mat (err _ h)
  obtain ⟨_,k2⟩ := afterLift h m (.inr rfl) f.mat (err _ pos)
  rw [a] at k1;rw [b] at k2
  have u := lower h d p (cv _ h) first k1 (inc _ h)
  have v := lower pos d p (cv _ pos) Kind.start k2 (inc _ pos)
  have g : R Kind.start r + R first r ≤ D.length := by
    have l := charges f.run j
    rw [z,Nat.add_zero] at l
    exact Nat.le_trans (budgets r).2.2.2.1 l
  have l : freePos (prev j) ∧ ¬freePos j :=
    (show ∀ i ∈ positions, dropHigh i → freePos (prev i) ∧ ¬freePos i by native_decide) _ h m
  have y := sparse h p
  rw [src,if_neg l.2] at u
  rw [(budgets _).2.2.1] at v
  simp only [due] at u v
  rw [billAt,if_pos m,feeAt,if_pos m,if_pos l.1,(budgets _).2.2.1,taxes,if_pos m,if_pos l.1]
  unfold uses lanes at y
  simp only [List.map_cons,List.sum_cons] at y
  omega

end
end MC.Cut.Strip.RankEdit.Pair
