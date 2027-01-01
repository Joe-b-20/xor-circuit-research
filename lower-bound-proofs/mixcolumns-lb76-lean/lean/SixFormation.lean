import SixBudget
import StagePair
namespace MC.Cut.Strip.Fold.Triad.Six
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Joint Routes Lens Flow Trail Portals Harbor Physical Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {x y : Mask} {g : Gate} {i : Nat}
theorem localPure (p : Valid F) (m : x ∈ stage F) (i : Nat) (s : i ∈ positions)
    (a : x &&& stripe i ≠ 0) : x &&& stripe i = x := by
  apply (stageInfo p.fr).2.2.1 x m i s
  intro h
  exact a (by simpa using MC.Cut.extract i s x 0 (h.trans (nib0 i).symm))

theorem formation (p : Valid F) (h : Tight F) (m : x ∈ wires F)
    (q : quiet x = true) (n : x ∉ primary (col 6)) :
    (x &&& stripe 5 ≠ 0 → x &&& (stripe 4 ||| stripe 5) = x) ∧
    (x &&& stripe 6 ≠ 0 → x &&& stripe 6 = x) := by
  by_cases z : x ∈ stage F
  · refine ⟨fun a => ?_,localPure p z _ (by decide)⟩
    have := localPure p z 5 (by decide) a
    bv_decide
  have k : x ∉ inputs := fun e => z ((stageInfo p.fr).1 e)
  obtain ⟨g,t,rfl⟩ := List.mem_map.mp ((List.mem_append.mp m).resolve_right k)
  have u : ¬claim F g := by
    simp only [quiet,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at q
    simp [claim,stray,q.1,q.2]
  have v : ¬finalSix g := by simpa [finalSix]
  have o := (h.full g t).resolve_right (fun a => a.elim u v)
  obtain ⟨j,a,b⟩ := o.resolve_left z
  have w := Physical.inside p (by decide) h.clean t a b
  have d : Lens.window j = (stripe 1 ||| stripe 2) ∨ Lens.window j = (stripe 4 ||| stripe 5) ∨
      Lens.window j = (stripe 6 ||| stripe 7) := by
    simp at a;rcases a with rfl|rfl|rfl <;> decide
  unfold seeAt at w
  have hi : val g &&& stripe 7 = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp q).2
  rcases d with e|e|e <;> rw [e] at w <;> unfold stripe at * <;> bv_decide

theorem exclTarget (p : Valid F) (h : Tight F)
    (a : y ∈ primary (col 6)) (m : x ∈ wires F) (b : x ^^^ y ∈ primary (col 6))
    (r : x ≠ 0) : False := by
  have tab : (primary (col 6)).all (fun u => (primary (col 6)).all (fun v => decide (v ≠ u →
      quiet (v ^^^ u) = true ∧ v ^^^ u ∉ primary (col 6) ∧ (v ^^^ u) &&& stripe 5 ≠ 0 ∧
      (v ^^^ u) &&& (stripe 4 ||| stripe 5) ≠ v ^^^ u))) := by native_decide
  have f := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp tab _ a) _ b)
  obtain ⟨q,n,t,e⟩ := f (by intro eq;exact r (by bv_decide))
  rw [show x ^^^ y ^^^ y = x by bv_decide] at q n t e
  exact e ((formation p h m q n).1 t)

theorem splitFinal (p : Valid F) (h : Tight F) (m : x ∈ wires F) (k : y ∈ wires F)
    (z : x ≠ 0) (w : y ≠ 0) (a : x ^^^ y ∈ primary (col 6)) (b : x &&& stripe 5 ≠ 0) :
    (x ^^^ y) &&& stripe 5 = x := by
  have d : x ∉ primary (col 6) := fun t => exclTarget p h t k (by rw [BitVec.xor_comm];exact a) w
  have u : y ∉ primary (col 6) := fun t => exclTarget p h t m a z
  have q : quiet x = true := Classical.byContradiction fun f => b (h.none _ m f)
  have f := (formation p h m q d).1 b
  have tab : (primary (col 6)).all (fun t => decide (quiet t = true ∧ t &&& stripe 6 ≠ 0 ∧
      t &&& (stripe 5 ||| stripe 6) = t)) := by native_decide
  obtain ⟨s,j,l⟩ := of_decide_eq_true (List.all_eq_true.mp tab _ a)
  have e : quiet y = true := by
    simp only [quiet,act,high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at q s ⊢
    bv_decide
  have c := (formation p h k e u).2 (by unfold stripe at *;bv_decide)
  unfold stripe at *;bv_decide

theorem pairs (p : Core.Least F) (h : Tight F) (m : x ∈ primary (col 6)) :
    x &&& stripe 5 ∈ stage F := by
  have table : (primary (col 6)).all (fun t => t &&& stripe 5 != 0 &&
      inputs.any (fun a => inputs.any (fun b => a ^^^ b == t &&& stripe 5 && singleLane (a ^^^ b)))) := by native_decide
  have info := List.all_eq_true.mp table _ m
  simp only [List.any_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at info
  obtain ⟨n,a,u,b,v,eq,pure⟩ := info
  rw [←eq]
  apply Core.inputPair p u v (singleOK pure)
  rw [eq]
  obtain ⟨g,t,rfl⟩ := hasGate p.valid m
  obtain ⟨l,r⟩ := Flow.parents p.valid t
  obtain ⟨c,d⟩ := Core.inputsNonzero p.valid.ok.1 p.valid.fr t
  by_cases z : g.1 &&& stripe 5 = 0
  · have k := splitFinal (x:=g.2) p.valid h r l d c (by rw [BitVec.xor_comm];exact m)
      (by unfold val at n;bv_decide)
    rw [BitVec.xor_comm] at k
    exact k.symm ▸ r
  rw [val,splitFinal p.valid h l r c d m z]
  exact l
end
end MC.Cut.Strip.Fold.Triad.Six
