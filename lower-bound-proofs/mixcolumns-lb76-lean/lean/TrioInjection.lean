import Rank235
namespace MC.Cut.Strip.Fold.Triad.Trio
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

variable {F : List Gate} {g : Gate} {x : Mask}

private def q := Multi.belt 3

/-- Entry of a stripe-2 value at a gate that sees stripe 3 or 4. -/
def injection (g : Gate) :=
  both g && (val g &&& q != 0) && !(Multi.both 3 g)

private def source (g : Gate) : Mask :=
  if g.1 &&& q = 0 then g.1 &&& stripe 2 else g.2 &&& stripe 2

private def generators (F : List Gate) := (F.filter injection).map source

private theorem generator {L : List Mask} (h : x ∈ L) : x ∈ Innovations.sums L := by
  induction L with
  | nil => simp at h
  | cons a as ih =>
    apply List.mem_append.mpr
    rcases List.mem_cons.mp h with rfl | m
    · exact .inr (List.mem_map.mpr ⟨0,Innovations.zero as,BitVec.xor_zero⟩)
    · exact .inl (ih m)

private theorem seed (m : g ∈ F) (a : val g &&& q ≠ 0)
    (b : g.1 &&& q = 0 ∨ g.2 &&& q = 0) :
    source g ∈ Innovations.sums (generators F) := by
  by_cases z : source g = 0
  · rw [z]; exact Innovations.zero _
  have t : injection g := by
    simp only [injection,both,Multi.both,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,
      bne_iff_ne,decide_eq_true_eq] 
    unfold source at z
    have e : q &&& mask = q := by decide
    have h : stripe 2 &&& mask = stripe 2 := by decide
    change ( _ ∧ _) ∧ ¬ ((g.1 &&& q ≠ 0 ∧ g.2 &&& q ≠ 0) ∧ val g &&& q ≠ 0)
    unfold val at *;bv_decide
  exact generator (List.mem_map_of_mem (List.mem_filter.mpr ⟨m,t⟩))

private theorem propagation (p : Valid F) (m : x ∈ wires F) :
    x &&& q ≠ 0 → x &&& stripe 2 ∈ Innovations.sums (generators F) := by
  apply ancestors (P:=fun y => y &&& q ≠ 0 → y &&& stripe 2 ∈ Innovations.sums (generators F))
    p.ok.1 _ _ m
  · intro y my _ nz
    have k : inputs.all (fun v => v &&& q == 0 || v &&& stripe 2 == 0) := by native_decide
    have t := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp k _ my)).resolve_left
      (fun h => nz (beq_iff_eq.mp h))
    rw [beq_iff_eq.mp t]
    exact Innovations.zero _
  intro g mg l r nz
  rw [show val g &&& stripe 2 = (g.1 &&& stripe 2) ^^^ (g.2 &&& stripe 2) by unfold val;bv_decide]
  by_cases a : g.1 &&& q = 0
  · have h := seed mg nz (.inl a)
    rw [source,if_pos a] at h
    have b : g.2 &&& q ≠ 0 := by unfold val at nz;bv_decide
    exact Innovations.add h (r b)
  by_cases b : g.2 &&& q = 0
  · have h := seed mg nz (.inr b)
    rw [source,if_neg a] at h
    exact Innovations.add (l a) h
  exact Innovations.add (l a) (r b)

theorem three (p : Valid F) : 3 ≤ (F.filter injection).length := by
  let W := (primary (col 3)).take 3
  have n : (Innovations.sums (W.map (fun x => x &&& stripe 2))).Nodup := by native_decide
  have k : W.all (fun x => x &&& q != 0) := by native_decide
  have inc : Innovations.sums (W.map (fun x => x &&& stripe 2)) ⊆
      Innovations.sums (generators F) := by
    apply Innovations.included
    intro a ma
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp ma
    exact propagation p (p.ok.2 _ (RankEdit.over 3 (by decide) (List.mem_of_mem_take m)))
      (bne_iff_ne.mp (List.all_eq_true.mp k _ m))
  have b := subLen n inc
  rw [Innovations.sumsize,Innovations.sumsize,List.length_map,generators,List.length_map] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b

private def trioCode : Code Mask where
  key x := x &&& mask
  blank := 0
  cancel x y := by bv_decide

private def leftOnly (g : Gate) := both g && val g &&& q == 0

theorem four (p : Valid F) : 4 ≤ (F.filter leftOnly).length := by
  let W := primary (col 2)
  have n : (W.map trioCode.key).Nodup := by native_decide
  have k : W.all (fun x => x &&& q == 0 && trioCode.key x != 0 &&
      !(inputs.map trioCode.key).contains (trioCode.key x)) := by native_decide
  have inc : W.map trioCode.key ⊆ (F.filter leftOnly).map (fun g => trioCode.key (val g)) := by
    intro a ma
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp ma
    have z := List.all_eq_true.mp k x m
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.not_eq_true',Bool.eq_false_iff,Ne,List.contains_iff_mem] at z
    have u := trioCode.first p.ok.1 (p.ok.2 _ (RankEdit.over 2 (by decide) m)) z.1.2 z.2
    obtain ⟨g,mg,v⟩ := List.mem_map.mp u
    obtain ⟨a,l⟩ := List.mem_filter.mp mg
    have b : val g &&& q = 0 := by
      have y : q &&& mask = q := by decide
      have d := z.1.1
      change val g &&& mask = x &&& mask at v
      bv_decide
    exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨a,
      Bool.and_eq_true_iff.mpr ⟨l,beq_iff_eq.mpr b⟩⟩,v⟩
  have d := subLen n inc
  rw [List.length_map,List.length_map] at d
  exact d

private theorem partition (F : List Gate) :
    (F.filter (Multi.both 3)).length + (F.filter injection).length +
      (F.filter leftOnly).length ≤ (F.filter both).length := by
  induction F with
  | nil => simp
  | cons g F ih =>
    have k : Multi.both 3 g → both g ∧ val g &&& q ≠ 0 := by
      simp only [Multi.both,both,Bool.and_eq_true,decide_eq_true_eq]
      have y : q &&& mask = q := by decide
      change ((g.1 &&& q ≠ 0 ∧ g.2 &&& q ≠ 0) ∧ val g &&& q ≠ 0) → _
      bv_decide
    have q1 : injection g → both g ∧ ¬Multi.both 3 g ∧ val g &&& q ≠ 0 := by
      intro t
      simp only [injection,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,bne_iff_ne] at t
      exact ⟨t.1.1,t.2,t.1.2⟩
    have q2 : leftOnly g → both g ∧ val g &&& q = 0 := by
      simp only [leftOnly,Bool.and_eq_true,beq_iff_eq,imp_self]
    simp only [List.filter_cons]
    grind only [List.length_cons]

theorem twentyFive (p : Valid F) : 25 ≤ (F.filter both).length := by
  have q : 18 ≤ (F.filter (Multi.both 3)).length := Multi.firstCost (i:=3) p.ok (by decide)
  have := three p
  have := four p
  have := partition F
  omega

end MC.Cut.Strip.Fold.Triad.Trio
