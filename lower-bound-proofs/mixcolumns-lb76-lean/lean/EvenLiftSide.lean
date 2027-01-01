import EvenLiftSound
import OddBasis
import SeparateHelpers

namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Footprint Routes
open Triple (act quiet face)
open MC.Side.EvenLift (Build)
open Seventh (highOnly)
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {E : Mask} {x y : Mask} {i j : Nat} {a : Nib}

private def bump (E : Mask) := nib 7 E ++ (0 : Nib)

private theorem validBump (oe : odd E = false) : bump E ∈ MC.Side.EvenLift.offsets := by
  exact (show ∀ a : Nib, parity a = false → a ++ (0 : Nib) ∈ MC.Side.EvenLift.offsets
    by native_decide) _ oe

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

private theorem normVertical
    (off : ∀ y ∈ wires F, ¬act y → odd y = false → nib 7 y ≠ 0 → nib 7 y = nib 7 E)
    (s : Triple.Pair i j) (o : parity a) (mx : x ∈ wires F)
    (u : nib i x = 0) (v : nib j x = 0) :
    norm a i x ∈ MC.Side.EvenLift.free (bump E) := by
  have noAct : act x = false := by
    simp only [act,bne_eq_false_iff_eq,stripe]
    unfold nib at u v
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
  rw [norm,u]
  by_cases ox : odd x
  · rw [if_pos ox]
    apply List.mem_cons_of_mem
    apply (show ∀ t : Nib, parity t → t ++ (0 : Nib) ∈ MC.Side.OddLift.free by native_decide)
    unfold odd parity at ox
    unfold parity at o ⊢
    bv_decide
  rw [if_neg ox]
  by_cases z : nib 7 x = 0
  · rw [z]
    exact List.mem_cons_of_mem _ (by decide : (0 : Nib) ++ (0 : Nib) ∈ MC.Side.OddLift.free)
  rw [off _ mx (by simp [noAct]) (by simpa using ox) z]
  exact List.mem_cons_self

private theorem normBuild (p : Valid F)
    (off : ∀ y ∈ wires F, ¬act y → odd y = false → nib 7 y ≠ 0 → nib 7 y = nib 7 E)
    (s : Triple.Pair i j) (iso : isolated F i j) (o : parity a)
    (mx : x ∈ wires F) (u : nib i x ≠ 0) : Build (bump E) (values F a i j) (norm a i x) := by
  have si : i = 0 ∨ i = 3 := s.imp And.left And.left
  let P (x : Mask) := nib i x ≠ 0 → Build (bump E) (values F a i j) (norm a i x)
  suffices P x from this u
  apply ancestors (P:=P) p.ok.1 _ _ mx
  · intro y m _ h
    have tab : inputs.all (fun t => decide (nib i t ≠ 0 → odd t = false ∧
        face i t ∈ MC.Side.OddLift.free)) := by
      rcases si with rfl|rfl <;> native_decide
    obtain ⟨k,b⟩ := of_decide_eq_true (List.all_eq_true.mp tab y m) h
    apply Build.base
    rw [norm,if_neg (by simp [k])]
    exact List.mem_cons_of_mem _ b
  intro g m l r h
  obtain ⟨ma,mb⟩ := Flow.parents p m
  have mv : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem m)
  have z := iso _ mv h
  have lo : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
  have hi : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
  by_cases q : quiet g.1
  · have k := Triple.faceQuiet si q
    unfold face at k
    have b : nib i g.2 ≠ 0 := by bv_decide
    rw [val,addNorm,normQuiet si q]
    simpa using r b
  by_cases t : quiet g.2
  · have k := Triple.faceQuiet si t
    unfold face at k
    have b : nib i g.1 ≠ 0 := by bv_decide
    rw [val,addNorm,normQuiet si t]
    simpa using l b
  rw [val,addNorm]
  apply Build.step
  · by_cases e : nib i g.1 = 0
    · have z2 := iso _ mb (by bv_decide)
      exact .base (normVertical off s o ma e (by bv_decide))
    exact l e
  · by_cases e : nib i g.2 = 0
    · have z1 := iso _ ma (by bv_decide)
      exact .base (normVertical off s o mb e (by bv_decide))
    exact r e
  rw [← addNorm]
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


private theorem activeFree (z : MC.Side.Val) (m : z ∈ MC.Side.EvenLift.free (bump E))
    (h : z.extractLsb' 0 4 ≠ 0) : z ∈ MC.Side.OddLift.units := by
  have n : z ≠ bump E := by unfold bump; bv_decide
  exact (show ∀ z ∈ MC.Side.OddLift.free, z.extractLsb' 0 4 ≠ 0 →
    z ∈ MC.Side.OddLift.units by native_decide) _ ((List.mem_cons.mp m).resolve_left n) h

private theorem pairedImpossible (p : Valid F) (oe : odd E = false)
    (off : ∀ y ∈ wires F, ¬act y → odd y = false → nib 7 y ≠ 0 → nib 7 y = nib 7 E)
    (s : Triple.Pair i j) (iso : isolated F i j) (n : (F.filter (own j)).length ≤ 6)
    (mx : x ∈ wires F) (my : y ∈ wires F)
    (h : nib i x ≠ 0) (same : nib i x = nib i y) (ox : odd x) (oy : odd y = false) : False := by
  let e := nib 7 x ^^^ nib 7 y
  have o : parity e := by
    unfold e
    unfold odd parity at ox oy
    unfold parity
    bv_decide
  let X := values F e i j
  have build {z : Mask} (m : z ∈ wires F) (a : nib i z ≠ 0) :
      Build (bump E) X (norm e i z) := normBuild p off s iso o m a
  have size : X.length ≤ 6 := by rwa [show X.length = (F.filter (own j)).length from List.length_map _]
  have all (t : MC.Side.Val) (m : t ∈ MC.Side.targets) : Build (bump E) X t := by
    obtain ⟨z,u,rfl⟩ := List.mem_map.mp (Triple.faceTargets (s.imp And.left And.left) m)
    rw [←normGoal (a:=e) m]
    exact build (p.ok.2 _ u) (activeTarget m)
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
    have u := (build mx h).mem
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
  apply MC.Side.EvenLift.impossible (validBump oe) size all paid even
  exact (build my (same ▸ h)).mem.imp_left (fun m => activeFree _ m low)

/-- With at most one nonzero even offset, an isolated side cannot fit in six
    helpers. An odd difference would collapse a helper, leaving a
    five-helper family whose possible lifts are all obstructed. -/
theorem isolatedSevenEven (p : Valid F) (d : (F.filter highOnly).length ≤ 6)
    (oe : odd E = false)
    (off : ∀ y ∈ wires F, ¬act y → odd y = false → nib 7 y ≠ 0 → nib 7 y = nib 7 E)
    (s : Triple.Pair i j) (m : (M F i j).length = 0) : 7 ≤ (F.filter (own j)).length := by
  have iso := isolatedOf p s m
  obtain ⟨_,x,y,w,h,rfl⟩ := isolatedPair p (by omega) s iso
  have same : nib i x = nib i y := by
    rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact w.zero
    exact w.three
  have diff := w.different
  have either : (odd x ∧ odd y = false) ∨ (odd y ∧ odd x = false) := by
    unfold odd parity
    unfold parity at diff
    bv_decide
  apply Nat.le_of_not_gt
  intro lo
  rcases either with ⟨ox,oy⟩ | ⟨oy,ox⟩
  · exact pairedImpossible p oe off s iso (by omega) w.left w.right h same ox oy
  exact pairedImpossible p oe off s iso (by omega) w.right w.left (same ▸ h) same.symm oy ox

theorem isolatedFourteenEven (p : Valid F) (d : (F.filter highOnly).length ≤ 6)
    (oe : odd E = false)
    (off : ∀ y ∈ wires F, ¬act y → odd y = false → nib 7 y ≠ 0 → nib 7 y = nib 7 E)
    (m : (M F 0 3).length = 0) : 14 ≤ (F.filter Triple.helper).length := by
  have a : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  have b : Triple.Pair 3 0 := .inr ⟨rfl,rfl⟩
  have := size F a
  have := size F b
  have := isolatedSevenEven p d oe off a m
  have := isolatedSevenEven p d oe off b (by omega)
  omega

end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
