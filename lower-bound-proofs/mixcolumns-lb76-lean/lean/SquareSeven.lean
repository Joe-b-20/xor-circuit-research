import SquareDebit
namespace MC.Cut.Strip.Fold.Triad.Straight
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge PortalFour
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j t r s u v w b k : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
open Three95

theorem countUnion (L : List Gate) (A B : Gate → Prop) (C : Gate → Bool)
    (ac : ∀ g, A g → C g) (bc : ∀ g, B g → C g) :
    (L.filter fun g => decide (A g)).length + (L.filter fun g => decide (B g)).length +
      (L.filter fun g => decide (C g ∧ ¬A g ∧ ¬B g)).length =
    (L.filter C).length + (L.filter fun g => decide (A g ∧ B g)).length := by
  induction L with
  | nil => simp
  | cons g L ih =>
    by_cases x : A g <;> by_cases y : B g <;> by_cases z : C g
    all_goals first | exact (z (ac _ x)).elim | exact (z (bc _ y)).elim |
      simp only [List.filter_cons,x,y,z,decide_true,decide_false,not_true_eq_false,not_false_eq_true,
        and_false,and_true,Bool.false_eq_true,↓reduceIte,List.length_cons] <;> omega

theorem squareSeven (p : Routes.Valid F) (bx : Fold.Band F r t X) (byy : Fold.Band F s t Y)
    (bz : Fold.Band F k v Z) (bw : Fold.Band F i v W)
    (tv : t ≠ v) (xy : X ≠ Y) (zw : Z ≠ W)
    (l : Lin ρ) (x : ρ X = 0) (y : ρ Y = 0) (z : ρ Z = 0) (w : ρ W = 0) :
    7 ≤ (F.filter (freeMap F ρ)).length := by
  let A := Side F t X Y
  let B := Side F v Z W
  let C := freeMap F ρ
  have ac (g) (m : A g) : C g := m.elim (fun a => ReaderCount.charge x (a.reader p))
    (fun a => ReaderCount.charge y (a.reader p))
  have bc (g) (m : B g) : C g := m.elim (fun a => ReaderCount.charge z (a.reader p))
    (fun a => ReaderCount.charge w (a.reader p))
  let D := F.filter fun g => decide (A g ∧ B g)
  let E := F.filter fun g => decide (C g ∧ ¬A g ∧ ¬B g)
  have pair (g) (m : g ∈ D) :
      ∃ a b, (a = X ∨ a = Y) ∧ (b = Z ∨ b = W) ∧ FromBand F t a g ∧ FromBand F v b g ∧
        a ≠ b ∧ val g = a ^^^ b := by
    obtain ⟨a1,b1⟩ := of_decide_eq_true (List.mem_filter.mp m).2
    obtain ⟨a,la,ma⟩ : ∃ a, (a = X ∨ a = Y) ∧ FromBand F t a g :=
      a1.elim (fun u => ⟨_,.inl rfl,u⟩) (fun u => ⟨_,.inr rfl,u⟩)
    obtain ⟨b,lb,mb⟩ : ∃ b, (b = Z ∨ b = W) ∧ FromBand F v b g :=
      b1.elim (fun u => ⟨_,.inl rfl,u⟩) (fun u => ⟨_,.inr rfl,u⟩)
    have ne : a ≠ b := by
      obtain ⟨_,_,ba,_⟩ := ma
      obtain ⟨_,_,bb,_⟩ := mb
      intro e;apply Triad.nonzero ba.pos ba.lane ba.ne
      rw [e];exact other ba.pos bb.pos tv bb.lane
    exact ⟨_,_,la,lb,ma,mb,ne,ReaderCount.pairVal (ma.reader p) (mb.reader p) ne⟩
  have sq (g) (m : g ∈ D) : Square X Y Z W (val g) := by
    obtain ⟨a,b,ha,hb,_,_,_,e⟩ := pair g m
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [Square,e]
  have reach (g) (m : g ∈ D) : ∃ h ∈ E, Child g h := by
    obtain ⟨a,b,ha,hb,ma,mb,ne,e⟩ := pair g m
    have fb : Foreign F b := by obtain ⟨_,_,bb,_⟩ := mb;exact bandForeign p bb
    obtain ⟨h,r,n,c⟩ := (ma.reader p).2.2.2 _ fb (Ne.symm ne) (mb.reader p).2.2.1
    have aa : ρ a = 0 := ha.elim (fun e => e.symm ▸ x) (fun e => e.symm ▸ y)
    have bb : ρ b = 0 := hb.elim (fun e => e.symm ▸ z) (fun e => e.symm ▸ w)
    have vanish : ρ (val g) = 0 := by rw [e,l.linear,aa,bb];rfl
    have free : C h := by
      apply decide_eq_true;refine ⟨n,?_⟩
      rcases c with e|e
      · exact .inl (e ▸ vanish)
      exact .inr (.inl (e ▸ vanish))
    exact ⟨h,List.mem_filter.mpr ⟨r,decide_eq_true ⟨free,
      fun u => u.elim (noChild p ma mb tv c) (noChild p ma mb tv c),
      fun u => u.elim (noChild p mb ma (Ne.symm tv) c) (noChild p mb ma (Ne.symm tv) c)⟩⟩,c⟩
  have debit := squareDebit (E:=E) p ((gatesND p.fr).filter _)
    (fun _ m => (List.mem_filter.mp m).1) (fun _ m => (List.mem_filter.mp m).1) sq reach
  have sum := countUnion F A B C ac bc
  have one := sideFour p bx byy xy x
  have two := sideFour p bz bw zw z
  unfold D E at debit
  unfold A B C at debit sum
  omega

#print axioms squareSeven
end
end MC.Cut.Strip.Fold.Triad.Straight
