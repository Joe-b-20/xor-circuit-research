import TailStructure
import TailCore

namespace MC.Cut.Strip.Fold.Triad.Physical.Tail
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {F : List Gate} {g : Gate} {x y : Mask}

def keep (g : Gate) :=
  val g &&& (stripe 3 ||| stripe 4) == 0 &&
  val g &&& (stripe 5 ||| stripe 6) != 0 &&
  !(primary (col 7)).contains (val g)

theorem kept {g : Gate} (q : keep g) :
    ¬activePair 3 4 g ∧ (active 5 g ∨ active 6 g) ∧ val g ∉ primary (col 7) := by
  obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp q
  have n : val g ∉ primary (col 7) := by simpa using c
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at a
  refine ⟨?_,?_,n⟩ <;> simp only [activePair,active,Bool.or_eq_true,bne_iff_ne] <;> bv_decide

private theorem column7 : ∀ a ∈ primary (col 7), ∀ b ∈ primary (col 7),
    (a ^^^ b) &&& (stripe 5 ||| stripe 6) = 0 ∨
    ((a ^^^ b) &&& stripe 7 ≠ 0 ∧ a ^^^ b ∉ primary (col 7)) := by
  have h : (primary (col 7)).all (fun a => (primary (col 7)).all (fun b =>
    decide ((a ^^^ b) &&& (stripe 5 ||| stripe 6) = 0 ∨
      ((a ^^^ b) &&& stripe 7 ≠ 0 ∧ a ^^^ b ∉ primary (col 7))))) := by native_decide
  exact fun a ma b mb => of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp h _ ma) _ mb)

private theorem noTargetParent (n : Narrow F)
    (v : x ^^^ y ∈ primary (col 7)) (w : y ∈ wires F)
    (f : free34 y) (e : ¬off56 y) (t : x &&& stripe 7 ≠ 0)
    (u : x ∈ wires F) (d : free34 x) (b : ¬off56 x) : False := by
  have z := column7 _ (n.tail _ u d b t) _ v
  rw [show x ^^^ (x ^^^ y) = y by bv_decide] at z
  exact z.elim e (fun r => r.2 (n.tail _ w f e r.1))

/-- Every output of column 7 merely copies its 5-6 projection from
one operand. A mixed operand could only be another output of column 7,
whose difference with this output is excluded by the finite table. -/
private theorem copied (n : Narrow F) (l : g.1 ∈ wires F) (r : g.2 ∈ wires F)
    (a : free34 g.1) (b : free34 g.2) (t : val g ∈ primary (col 7)) :
    off56 g.1 ∨ off56 g.2 := by
  by_cases x : off56 g.1
  · exact .inl x
  by_cases y : off56 g.2
  · exact .inr y
  have z : val g &&& stripe 7 ≠ 0 :=
    bne_iff_ne.mp (List.all_eq_true.mp
      (show (primary (col 7)).all (fun x => x &&& stripe 7 != 0) by native_decide) _ t)
  by_cases k : g.1 &&& stripe 7 = 0
  · have j : g.2 &&& stripe 7 ≠ 0 := by unfold val at z; bv_decide
    have t' : g.2 ^^^ g.1 ∈ primary (col 7) := by rw [BitVec.xor_comm]; exact t
    exact False.elim (noTargetParent n t' l a x j r b y)
  exact False.elim (noTargetParent n t r b y k l a x)

private def moves (F : List Gate) :=
  (F.filter keep).map fun g => Multi.byte 5 (val g)

private def basis : List MC.Tail.Val := [0,1,2,4,8,16,32,64,128]

private theorem targetProjection :
    MC.Tail.targets ⊆ ((outputs.filter fun x => x &&& (stripe 3 ||| stripe 4) == 0).map
      (Multi.byte 5)) := by native_decide

private theorem zero (e : off56 x) : Multi.byte 5 x = 0 :=
  (Multi.byteZero (by decide : 5 ∈ positions) _).mpr e

private theorem small (e : x &&& stripe 6 = 0) : Multi.byte 5 x < 16 := by
  have u : nib 6 x = 0 := by unfold nib stripe at *;bv_decide
  change nib 6 x ++ nib 5 x < (16 : BitVec 8)
  rw [u]
  bv_decide

private theorem projected (p : Valid F) (n : Narrow F) (P : MC.Tail.Val → Prop)
    (base : ∀ t ∈ basis, P t)
    (pure : ∀ t ∈ moves F, t < 16 → P t)
    (step : ∀ a b, P a → P b → a ^^^ b ∈ moves F → P (a ^^^ b)) :
    ∀ t ∈ MC.Tail.targets, P t := by
  intro t mt
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp (targetProjection mt)
  obtain ⟨o,v⟩ := List.mem_filter.mp m
  apply ancestors (P := fun y => free34 y → P (Multi.byte 5 y)) p.ok.1 _ _ (p.ok.2 _ o)
    (beq_iff_eq.mp v)
  · intro y my _ _
    exact base _ ((by native_decide : inputs.map (Multi.byte 5) ⊆ basis)
      (List.mem_map_of_mem my))
  intro g mg h1 h2 d
  by_cases z : off56 (val g)
  · rw [zero z]
    exact base _ (by decide)
  have add (u : val g ∉ primary (col 7)) : Multi.byte 5 (val g) ∈ moves F := by
    apply List.mem_map.mpr
    refine ⟨g,List.mem_filter.mpr ⟨mg,?_⟩,rfl⟩
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr d,bne_iff_ne.mpr z⟩,by simpa using u⟩
  by_cases j : val g &&& stripe 6 = 0
  · have u : val g ∉ primary (col 7) := by
      intro e
      exact bne_iff_ne.mp (List.all_eq_true.mp
        (show (primary (col 7)).all (fun x => x &&& stripe 6 != 0) by native_decide) _ e) j
    exact pure _ (add u) (small j)
  have w := allWires p.ok.1 mg
  have l : g.1 ∈ wires F := w (by simp [eqn])
  have r : g.2 ∈ wires F := w (by simp [eqn])
  have u : free34 g.1 ∧ free34 g.2 := by
    have a := n.disjoint _ l
    have b := n.disjoint _ r
    unfold free34 at *
    unfold val at d j
    bv_decide
  rw [Multi.byteVal]
  by_cases q : val g ∈ primary (col 7)
  · rcases copied n l r u.1 u.2 q with k | k
    · rw [zero k];simpa using h2 u.2
    rw [zero k];simpa using h1 u.1
  exact step _ _ (h1 u.1) (h2 u.2) (by rw [← Multi.byteVal];exact add q)

private def helpers (F : List Gate) :=
  (moves F).filter (fun v => decide (v ∉ MC.Tail.targets))

private theorem reachable (p : Valid F) (n : Narrow F) :
    ∀ t ∈ MC.Tail.targets, MC.Tail.Reach (helpers F) t := by
  apply projected p n
  · exact fun _ b => .base b
  · intro t m s
    have h : t ∉ MC.Tail.targets := fun u =>
      (show ∀ v ∈ MC.Tail.targets, ¬v < 16 by native_decide) _ u s
    exact .pure s (List.mem_filter.mpr ⟨m,decide_eq_true h⟩)
  intro a b u v m
  apply MC.Tail.Reach.step u v
  by_cases k : a ^^^ b ∈ MC.Tail.targets
  · exact .inl k
  exact .inr (List.mem_filter.mpr ⟨m,decide_eq_true k⟩)

private theorem splitCount (L : List MC.Tail.Val) :
    (L.filter (fun v => decide (v ∈ MC.Tail.targets))).length +
    (L.filter (fun v => decide (v ∉ MC.Tail.targets))).length = L.length := by
  induction L with
  | nil => rfl
  | cons v vs ih =>
    by_cases m : v ∈ MC.Tail.targets <;> simp [m] at ih ⊢ <;> omega

theorem thirteen (p : Valid F) (n : Narrow F)
    (lower : ∀ H : List MC.Tail.Val,
      (∀ t ∈ MC.Tail.targets, MC.Tail.Reach H t) → 5 ≤ H.length) :
    13 ≤ (F.filter keep).length := by
  have u := lower _ (reachable p n)
  have h := projected p n (fun t => t ∈ basis ∨ t ∈ moves F)
    (fun _ b => .inl b) (fun _ m _ => .inr m) (fun _ _ _ _ m => .inr m)
  have sub : MC.Tail.targets ⊆ (moves F).filter (fun v => decide (v ∈ MC.Tail.targets)) := by
    intro t m
    have d := (show ∀ y ∈ MC.Tail.targets, y ∉ basis by native_decide) t m
    exact List.mem_filter.mpr ⟨(h _ m).resolve_left d,decide_eq_true m⟩
  have r := subLen (by native_decide : MC.Tail.targets.Nodup) sub
  rw [show MC.Tail.targets.length = 8 by rfl] at r
  have eq := splitCount (moves F)
  have eq' : (moves F).length = (F.filter keep).length := List.length_map _
  unfold helpers at u
  omega

end MC.Cut.Strip.Fold.Triad.Physical.Tail
