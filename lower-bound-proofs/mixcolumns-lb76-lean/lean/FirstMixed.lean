import LostFirst
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}

/-- The first mixed value must read a pure value from each side. -/
theorem firstMixed (p : Valid F) (s : Triple.Pair i j) (m : x ∈ wires F)
    (a : nib i x ≠ 0) (b : nib j x ≠ 0) :
    ∃ g ∈ F, Triple.helper g ∧ nib i (val g) ≠ 0 ∧ nib j (val g) ≠ 0 ∧
      (nib i g.1 ≠ 0 ∧ nib j g.1 = 0 ∧ nib i g.2 = 0 ∧ nib j g.2 ≠ 0 ∨
       nib i g.2 ≠ 0 ∧ nib j g.2 = 0 ∧ nib i g.1 = 0 ∧ nib j g.1 ≠ 0) := by
  apply Classical.byContradiction
  intro no
  suffices h : nib i x = 0 ∨ nib j x = 0 from h.elim a b
  apply ancestors (P:=fun x => nib i x = 0 ∨ nib j x = 0) p.ok.1 _ _ m
  · intro y u _
    have tab : inputs.all (fun v => decide (nib i v = 0 ∨ nib j v = 0)) := by
      rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> native_decide
    exact of_decide_eq_true (List.all_eq_true.mp tab y u)
  intro g mg l r
  by_cases u : nib i (val g) = 0
  · exact .inl u
  by_cases v : nib j (val g) = 0
  · exact .inr v
  have iv : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
  have jv : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
  have c (y : Mask) (h : Triple.quiet y) : nib i y = 0 ∧ nib j y = 0 := by
    obtain ⟨k,t⟩ := Prod.mk.inj ((quietView s).mp h)
    exact ⟨by unfold face at k;bv_decide,t⟩
  have cl : ¬Triple.quiet g.1 := by intro h;have := c _ h;bv_decide
  have cr : ¬Triple.quiet g.2 := by intro h;have := c _ h;bv_decide
  have active : Triple.act (val g) := by
    apply bne_iff_ne.mpr
    have si : i = 0 ∨ i = 3 := s.imp And.left And.left
    rcases si with rfl|rfl <;> unfold nib at u <;> unfold stripe <;> bv_decide
  have non : ¬Triple.terminal g := by
    intro o
    have tr := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp o).2
    have z : nib 3 (val g) = 0 ∨ nib 0 (val g) = 0 :=
      tr.imp (fun q => beq_iff_eq.mp (Bool.and_eq_true_iff.mp q).1)
        (fun q => beq_iff_eq.mp (Bool.and_eq_true_iff.mp q).1)
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact z.elim v u
    exact z.elim u v
  have d : Triple.helper g := by simp [Triple.helper,Triple.live,feed,active,cl,cr,non]
  exact (no ⟨g,mg,d,u,v,by bv_decide⟩).elim

theorem sixOther (p : Valid F) (s : Triple.Pair i j) (m : x ∈ wires F)
    (a : nib i x ≠ 0) (b : nib j x ≠ 0) :
    6 ≤ (F.filter (fun g => Triple.helper g && nib j (val g) != 0)).length := by
  obtain ⟨g,k,d,_,q,h⟩ := firstMixed p s m a b
  obtain ⟨v,t,u,l⟩ : ∃ v, (v = g.1 ∨ v = g.2) ∧ nib j v = 0 ∧ nib i v ≠ 0 := by
    rcases h with h|h
    · exact ⟨g.1,.inl rfl,h.2.1,h.1⟩
    exact ⟨g.2,.inr rfl,h.2.1,h.1⟩
  have t' : Triple.Pair j i := s.symm.imp And.symm And.symm
  obtain ⟨B,n,c,notB⟩ := LostFirst.eraseFirst p t' t u l
  let A := fun g => Triple.helper g && nib j (val g) != 0
  have h : A g := Bool.and_eq_true_iff.mpr ⟨d,bne_iff_ne.mpr q⟩
  have y (e : Gate) (z : B e) : A e := Bool.and_eq_true_iff.mpr ⟨(c e z).1,bne_iff_ne.mpr (c e z).2⟩
  have w (G : List Gate) : (G.filter B).length + (if g ∈ G then 1 else 0) ≤ (G.filter A).length := by
    induction G with
    | nil => simp
    | cons e G ih =>
      simp only [List.filter_cons,List.mem_cons]
      have := y e
      grind only [List.length_cons]
  have := w F
  rw [if_pos k] at this
  change 6 ≤ (F.filter A).length
  omega

theorem sixPlusPure (p : Valid F) (s : Triple.Pair i j) (m : x ∈ wires F)
    (a : nib i x ≠ 0) (b : nib j x ≠ 0) :
    6 + (P F i j).length ≤ (F.filter Triple.helper).length := by
  have l := sixOther p s m a b
  let A := fun g => Triple.helper g && nib j (val g) != 0
  have t (G : List Gate) :
      (G.filter A).length + (G.filter (pureHelper i j)).length ≤ (G.filter Triple.helper).length := by
    induction G with
    | nil => simp
    | cons e G ih =>
      have z : pureHelper i j e → Triple.helper e ∧ ¬A e := by
        intro c
        obtain ⟨w,r⟩ := Bool.and_eq_true_iff.mp c
        have n : ¬terminal e := fun q => Triple.disjoint i (s.imp And.left And.left) q w
        have h := (Bool.and_eq_true_iff.mp w).1
        exact ⟨by simp [Triple.helper,h,n],fun u => bne_iff_ne.mp (Bool.and_eq_true_iff.mp u).2 (beq_iff_eq.mp r)⟩
      have u : A e → Triple.helper e := fun q => (Bool.and_eq_true_iff.mp q).1
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  rw [P,List.length_map]
  exact Nat.le_trans (Nat.add_le_add_right l _) (t F)

theorem tenPureOne (p : Valid F) (s : Triple.Pair i j) (l : 4 ≤ (P F i j).length) :
    10 ≤ (F.filter Triple.helper).length := by
  apply Nat.le_of_not_gt
  intro n
  obtain ⟨g,m,_,_,_,_,a,b,_⟩ := varies p s (by omega)
  have := sixPlusPure p s (tailVal (List.mem_map_of_mem m)) a b
  omega

end
end MC.Cut.Strip.Fold.Triad.TwoGap
