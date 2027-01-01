import TripleLiftSound
import OddLiftSound
import OddBasis
import SeparateHelpers

namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Footprint Routes
open Triple (act quiet face)
open MC.Side.TripleLift (Build low)
open Seventh (highOnly)
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {x y : Mask} {i j : Nat} {a b : Nib}

private def norm (a : Nib) (i : Nat) (x : Mask) : MC.Side.Val :=
  (if odd x then nib 7 x ^^^ a ^^^ 1 else nib 7 x) ++ nib i x

private def values (F : List Gate) (a : Nib) (i j : Nat) :=
  (F.filter (own j)).map fun g => norm a i (val g)

private theorem addNorm (a : Nib) (i : Nat) (x y : Mask) :
    norm a i (x ^^^ y) = norm a i x ^^^ norm a i y := by
  unfold norm odd
  rw [nibXor,nibXor]
  unfold parity
  bv_decide

private theorem normQuiet (s : i = 0 ∨ i = 3) (q : quiet x) : norm a i x = 0 := by
  have v := Triple.faceQuiet s q
  unfold face at v
  unfold norm odd parity
  bv_decide

private theorem normGoal (m : face i x ∈ MC.Side.targets) : norm a i x = face i x := by
  have e := (show ∀ t ∈ MC.Side.targets, MC.Side.OddLift.odd t = false by native_decide) _ m
  unfold MC.Side.OddLift.odd face at e
  unfold norm face odd parity
  bv_decide

private theorem activeTarget (m : face i x ∈ MC.Side.targets) : nib i x ≠ 0 := by
  have z := (show ∀ t ∈ MC.Side.targets, t.extractLsb' 0 4 ≠ 0 by native_decide) _ m
  unfold face at z
  bv_decide

private theorem normVertical (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (s : Triple.Pair i j) (o : parity a) (mx : x ∈ wires F)
    (u : nib i x = 0) (v : nib j x = 0) :
    norm a i x ∈ MC.Side.OddLift.free := by
  have off : act x = false := by
    simp only [act,bne_eq_false_iff_eq,stripe]
    unfold nib at u v
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
  rw [norm,u]
  by_cases ox : odd x
  · rw [if_pos ox]
    apply (show ∀ t : Nib, parity t → t ++ (0 : Nib) ∈ MC.Side.OddLift.free by native_decide)
    unfold odd parity at ox
    unfold parity at o ⊢
    bv_decide
  rw [if_neg ox,noEven p d mx off (by simpa using ox)]
  decide

private theorem admitNorm {g : Gate} (s : Triple.Pair i j) (m : g ∈ F)
    (h : nib i (val g) ≠ 0) (z : nib j (val g) = 0)
    (q : ¬quiet g.1) (t : ¬quiet g.2) :
    norm a i (val g) ∈ MC.Side.targets ∨ norm a i (val g) ∈ values F a i j := by
  have si : i = 0 ∨ i = 3 := s.imp And.left And.left
  by_cases b : face i (val g) ∈ MC.Side.targets
  · left
    exact (normGoal (a:=a) b).symm ▸ b
  right
  have va : act (val g) := by
    simp only [act,bne_iff_ne,stripe]
    unfold nib at h
    rcases si with rfl|rfl <;> bv_decide
  have live : Triple.live g := by simp [Triple.live,Triple.feed,va,q,t]
  have nt : ¬Triple.terminal g := by
    intro term
    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp term).2 with e|e
    · obtain ⟨eqz,v⟩ := Bool.and_eq_true_iff.mp e
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact b (List.contains_iff_mem.mp v)
      exact h (beq_iff_eq.mp eqz)
    obtain ⟨eqz,v⟩ := Bool.and_eq_true_iff.mp e
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h (beq_iff_eq.mp eqz)
    exact b (List.contains_iff_mem.mp v)
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨m,by simp [own,Triple.helper,live,nt,z]⟩)


private def reachedLow (X : List MC.Side.Val) (b : Nib) (w : Nib) :=
  ∃ u, Build b X u ∧ low u = w

private theorem lowNorm (a : Nib) (i : Nat) (x : Mask) : low (norm a i x) = nib i x := by
  unfold low norm;bv_decide

/-- Every mixed wire keeps an earlier low witness in the side program.
Only at the fixed mixed label can a change of height be imported. -/
private theorem normBuild (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (s : Triple.Pair i j) (same : ∀ z ∈ wires F, nib i z ≠ 0 → nib j z ≠ 0 → nib i z = b)
    (o : parity a) (mx : x ∈ wires F) (zx : nib j x = 0) :
    Build b (values F a i j) (norm a i x) := by
  let X := values F a i j
  have si : i = 0 ∨ i = 3 := s.imp And.left And.left
  let P (v : Mask) :=
    (nib j v = 0 → Build b X (norm a i v)) ∧ reachedLow X b (nib i v)
  have made {v : Mask} (m : Build b X (norm a i v)) : P v :=
    ⟨fun _ => m,_,m,lowNorm _ _ _⟩
  suffices P x from this.1 zx
  apply ancestors (P:=P) p.ok.1 _ _ mx
  · intro y m _
    have tab : inputs.all (fun t => decide (nib i t ≠ 0 → odd t = false ∧
        face i t ∈ MC.Side.OddLift.free)) := by
      rcases si with rfl|rfl <;> native_decide
    by_cases h : nib i y = 0
    · refine ⟨fun u => .base (normVertical p d s o (List.mem_append_right _ m) h u),
        0,.base (by decide),?_⟩
      rw [h];rfl
    obtain ⟨k,w⟩ := of_decide_eq_true (List.all_eq_true.mp tab y m) h
    apply made
    apply Build.base
    rw [norm,if_neg (by simp [k])]
    exact w
  intro g m l r
  obtain ⟨ma,mb⟩ := Flow.parents p m
  have mv : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem m)
  have iv : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
  have jv : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
  have sa := same _ ma
  have sb := same _ mb
  have sv := same _ mv
  by_cases h : nib i (val g) = 0
  · refine ⟨fun u => .base (normVertical p d s o mv h u),0,.base (by decide),?_⟩
    rw [h];rfl
  have carry (mixed : nib j (val g) ≠ 0 ∨ nib j g.1 ≠ 0 ∨ nib j g.2 ≠ 0) :
      reachedLow X b (nib i (val g)) ∧ nib i (val g) = b := by
    have q : nib i (val g) = b ∧
        (nib i (val g) = nib i g.1 ∨ nib i (val g) = nib i g.2) := by bv_decide
    exact ⟨q.2.elim (fun e => e.symm ▸ l.2) (fun e => e.symm ▸ r.2),q.1⟩
  by_cases z : nib j (val g) = 0
  case neg => exact ⟨fun u => (z u).elim,(carry (.inl z)).1⟩
  apply made
  by_cases q : quiet g.1
  · have e := (Prod.mk.inj ((Triple.quietView s).mp q)).2
    rw [val,addNorm,normQuiet si q]
    simpa using r.1 (by bv_decide)
  by_cases t : quiet g.2
  · have e := (Prod.mk.inj ((Triple.quietView s).mp t)).2
    rw [val,addNorm,normQuiet si t]
    simpa using l.1 (by bv_decide)
  have dest := admitNorm (a:=a) s m h z q t
  by_cases u : nib j g.1 = 0
  · have v : nib j g.2 = 0 := by bv_decide
    rw [val,addNorm]
    apply Build.step (l.1 u) (r.1 v)
    rw [←addNorm]
    exact dest
  obtain ⟨⟨_,w,e⟩,k⟩ := carry (.inr (.inl u))
  exact .jump w ((lowNorm _ _ _).trans k) (e.trans (lowNorm _ _ _).symm) dest

private theorem activeFree (z : MC.Side.Val) (m : z ∈ MC.Side.OddLift.free)
    (h : z.extractLsb' 0 4 ≠ 0) : z ∈ MC.Side.OddLift.units :=
  (show ∀ z ∈ MC.Side.OddLift.free, z.extractLsb' 0 4 ≠ 0 →
    z ∈ MC.Side.OddLift.units by native_decide) _ m h

theorem pairedImpossibleFixed (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (s : Triple.Pair i j) (fixed : ∀ z ∈ wires F, nib i z ≠ 0 → nib j z ≠ 0 → nib i z = b) (n : (F.filter (own j)).length ≤ 6)
    (mx : x ∈ wires F) (my : y ∈ wires F)
    (h : nib i x ≠ 0) (same : nib i x = nib i y) (ox : odd x) (oy : odd y = false)
    (zx : nib j x = 0) (zy : nib j y = 0) : False := by
  let e := nib 7 x ^^^ nib 7 y
  have o : parity e := by
    unfold e
    unfold odd parity at ox oy
    unfold parity
    bv_decide
  let X := values F e i j
  have build {z : Mask} (m : z ∈ wires F) (a : nib j z = 0) :
      Build b X (norm e i z) := normBuild p d s fixed o m a
  have size : X.length ≤ 6 := by rwa [show X.length = (F.filter (own j)).length from List.length_map _]
  have all (t : MC.Side.Val) (m : t ∈ MC.Side.targets) : Build b X t := by
    have sub : MC.Side.targets ⊆ (outputs.filter (fun z => nib j z == 0)).map (face i) := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
    obtain ⟨z,u,rfl⟩ := List.mem_map.mp (sub m)
    obtain ⟨u,r⟩ := List.mem_filter.mp u
    rw [←normGoal (a:=e) m]
    exact build (p.ok.2 _ u) (beq_iff_eq.mp r)
  let Y := norm e i y
  have even : MC.Side.OddLift.odd Y = false := by
    unfold Y norm
    rw [if_neg (by simp [oy])]
    unfold MC.Side.OddLift.odd
    unfold odd parity at oy
    bv_decide
  have low : Y.extractLsb' 0 4 ≠ 0 := by
    unfold Y norm
    bv_decide
  have rel : norm e i x = Y ^^^ 16 := by
    unfold Y norm e
    rw [if_pos ox,if_neg (by simp [oy])]
    bv_decide
  have paid : Y ^^^ 16 ∈ X := by
    have u := (build mx zx).mem
    rw [rel] at u
    have v : MC.Side.OddLift.odd (Y ^^^ 16) := by
      unfold MC.Side.OddLift.odd at even ⊢
      bv_decide
    rcases u with a|a|a
    · have j := activeFree _ a (by bv_decide)
      have bad := (show ∀ t ∈ MC.Side.OddLift.units, ¬MC.Side.OddLift.odd t by native_decide) _ j
      exact (bad v).elim
    · have bad := (show ∀ t ∈ MC.Side.targets, ¬MC.Side.OddLift.odd t by native_decide) _ a
      exact (bad v).elim
    exact a
  have c : Y ∈ MC.Side.OddLift.units ∨ Y ∈ MC.Side.targets ∨ Y ∈ X :=
    (build my zy).mem.imp_left (fun m => activeFree _ m low)
  exact MC.Side.TripleLift.impossible size all paid even c

end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
