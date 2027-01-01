import SinglePairBill
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
noncomputable section
variable {F : List Gate} {g : Gate} {x y z : Mask}

def special (g : Gate) := pure2 g && val g &&& stripe 2 == val g &&
  ((primary (col 2)).map (fun x => x &&& stripe 2)).contains (val g)

private theorem rowTwoMasks (h : x ∈ primary (col 2)) :
    x = 0x04040602 ∨ x = 0x04060204 ∨ x = 0x06020404 ∨ x = 0x02040406 := by
  rw [show primary (col 2) = ([0x04040602,0x04060204,0x06020404,0x02040406] : Word)
      by native_decide] at h
  simpa using h

/-- Distinct required rows have distinct projections on both stripes.
Consequently no earlier row can replace a single-stripe parent. -/
private theorem stripeTriple (m : z ∈ primary (col 2)) (e : z = x ^^^ y)
    (a : x ≠ z) (b : y ≠ z)
    (l : x ∈ primary (col 2) ∨ x &&& stripe 2 = 0 ∨ x &&& stripe 2 = x)
    (r : y ∈ primary (col 2) ∨ y &&& stripe 2 = 0 ∨ y &&& stripe 2 = y) :
    x = z &&& stripe 2 ∨ y = z &&& stripe 2 := by
  have u := l.imp_left rowTwoMasks
  have v := r.imp_left rowTwoMasks
  have := rowTwoMasks m
  unfold stripe at u v ⊢
  bv_decide

private theorem localTwoKind (p : Valid F)
    (thin : ∀ g ∈ F, pure2 g → val g ∈ stage F)
    (w : x ∈ wires F) (q : seeAt 2 x = x) :
    x ∈ primary (col 2) ∨ x &&& stripe 2 = 0 ∨ x &&& stripe 2 = x := by
  by_cases m : x ∈ primary (col 2)
  · exact .inl m
  by_cases n : x &&& stripe 2 = 0
  · exact .inr (.inl n)
  have t : x ∈ stage F := by
    rcases List.mem_append.mp w with u|u
    · obtain ⟨g,k,rfl⟩ := List.mem_map.mp u
      apply thin g k
      have cond : Triple.quiet (val g) ∧ val g &&& TwoHoles.in12 ≠ 0 := by
        rw [seeAt,show Lens.window 2 = 0x06060606 by native_decide] at q
        unfold stripe at n
        simp only [Triple.quiet,Triple.act,Triple.high,TwoHoles.in12,stripe,Bool.and_eq_true,
          Bool.not_eq_true',beq_iff_eq,bne_eq_false_iff_eq]
        bv_decide
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨cond.1,bne_iff_ne.mpr cond.2⟩,by simpa using m⟩,
        beq_iff_eq.mpr q⟩
    exact (stageInfo p.fr).1 u
  have nz : nib 2 x ≠ 0 := by unfold nib;unfold stripe at n;bv_decide
  exact .inr (.inr ((stageInfo p.fr).2.2.1 x t 2 (by decide) nz))

private theorem specialMem (m : z ∈ primary (col 2)) (w : z &&& stripe 2 ∈ wires F) :
    z &&& stripe 2 ∈ (F.filter special).map val := by
  have tab : (primary (col 2)).all (fun a => decide (a &&& stripe 2 ∉ inputs) &&
      special (a &&& stripe 2,0)) := by native_decide
  obtain ⟨n,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tab _ m)
  obtain ⟨g,u,e⟩ := List.mem_map.mp
    ((List.mem_append.mp w).resolve_right (of_decide_eq_true n))
  refine List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨u,?_⟩,e⟩
  unfold special pure2 TwoHoles.aux2 at b ⊢
  rw [show val (z &&& stripe 2,0) = z &&& stripe 2 by exact BitVec.xor_zero] at b
  rw [e]
  exact b

/-- At most one of the four stripe-two rows can be made with parents
outside the two-stripe window. Each remaining row requires a distinct
three-input stripe-two value if all local nonoutputs are in the stage. -/
theorem triples (p : Valid F) (m : 2 ∈ affected F) (z : 2 ∉ branchBlocks F)
    (thin : ∀ g ∈ F, pure2 g → val g ∈ stage F) : 3 ≤ (F.filter special).length := by
  obtain ⟨d,h⟩ := twoLocalExit p m z
  let A := (primary (col 2)).map (fun x => x &&& stripe 2)
  have sub : A ⊆ (val d &&& stripe 2) :: (F.filter special).map val := by
    intro t mt
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mt
    obtain ⟨g,u,rfl⟩ := TwoHoles.hasGate p mx
    have use : usedAt F 2 (val g) := decide_eq_true (.inl ⟨_,mx,.here⟩)
    have q : seeAt 2 (val g) = val g := beq_iff_eq.mp (List.all_eq_true.mp
      (show (primary (col 2)).all (fun x => seeAt 2 x == x) by native_decide) _ mx)
    by_cases off : seeAt 2 g.1 ≠ g.1 ∨ seeAt 2 g.2 ≠ g.2
    · rw [h _ u use q off];exact List.mem_cons_self
    obtain ⟨l,r⟩ := Flow.parents p u
    obtain ⟨a,b⟩ := Core.Trim.stampEarly p.ok.1 p.fr u
    have x : g.1 ≠ val g := fun w => Nat.lt_irrefl _ (w ▸ a)
    have y : g.2 ≠ val g := fun w => Nat.lt_irrefl _ (w ▸ b)
    have i := localTwoKind p thin l (Classical.byContradiction (fun d => off (.inl d)))
    have j := localTwoKind p thin r (Classical.byContradiction (fun d => off (.inr d)))
    apply List.mem_cons_of_mem
    apply specialMem mx
    rcases stripeTriple mx rfl x y i j with eq|eq
    · rw [←eq];exact l
    rw [←eq];exact r
  have count := subLen (show A.Nodup by unfold A;native_decide) sub
  rw [show A.length = 4 by rfl,List.length_cons,List.length_map] at count
  omega
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
