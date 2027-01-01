import SinglePairBill
import TwoPrepaid
import PaidTargets

namespace MC.Gift
variable {a b x : Val} {H : List Val}
def Allowed (H : List Val) (a b x : Val) :=
  x ∈ targets ∨ (x ∈ H ∧ x ≠ a ∧ x ≠ b)


theorem getPair [Seed] (m : x ∈ pairs1 ∨ x ∈ pairs2) (u : x ∈ H) : Reach H x := by
  let units : List Val := [1,2,4,8,16,32,64,128]
  have t : ∀ x ∈ pairs1 ++ pairs2, ∃ a ∈ units, ∃ b ∈ units, a ^^^ b = x := by
    native_decide
  obtain ⟨a,l,b,k,e⟩ := t _ (List.mem_append.mpr m)
  have read (y : Val) (r : y ∈ units) : Reach H y :=
    .base (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ r))
  rw [←e] at u ⊢
  exact .step (read _ l) (read _ k) (.inr u)

theorem paidSix (wa : a ∈ pairs1) (wb : b ∈ pairs2) (ma : a ∈ H) (mb : b ∈ H)
    (c : Allowed H a b x)
    (w : letI : Seed := ⟨x⟩; ∀ t ∈ targets, Reach H t) : 6 ≤ H.length := by
  letI : Seed := ⟨x⟩
  have one : a ≠ 0 := (show ∀ q ∈ pairs1, q ≠ 0 by decide) _ wa
  have two : b ≠ 0 := (show ∀ q ∈ pairs2, q ≠ 0 by decide) _ wb
  have ne : b ≠ a := (show ∀ a ∈ pairs1, ∀ b ∈ pairs2, b ≠ a by decide) _ wa _ wb
  have ml : b ∈ H.erase a := (List.mem_erase_of_ne ne).mpr mb
  have a1 := (initial w).more (getPair (.inl wa) ma) one
  have a2 := a1.more (getPair (.inr wb) mb) two
  have e : ((H.erase a).erase b).length = H.length - 1 - 1 := by
    rw [List.length_erase_of_mem ml,List.length_erase_of_mem ma]
  apply Nat.le_of_not_gt;intro l
  rcases c with m|⟨v,s,t⟩
  · exact safe 3 a2 (by omega) (allOutputs _ m _ wa _ wb)
  have k : x ∈ (H.erase a).erase b :=
    (List.mem_erase_of_ne t).mpr ((List.mem_erase_of_ne s).mpr v)
  by_cases z : x = 0
  · -- A nonzero projection is required for an auxiliary.
    subst x
    have r : 0 ∉ known := a2.z ∘ (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
    have v : Available H (b::a::known) (((H.erase a).erase b).erase 0) := by
      refine ⟨a2.b,a2.r,a2.z,?_⟩
      intro y p u
      exact (a2.covers y p u).imp_right (List.mem_erase_of_ne u).mpr
    exact safe 2 v (by rw [List.length_erase_of_mem k];omega) (allGifts _ _ wa _ wb)
  have t : x ∈ b::a::known := by
    have r : gift = x := if_neg z
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl r.symm)))
  have v : Available H (b::a::known) (((H.erase a).erase b).erase x) := by
    refine ⟨a2.b,a2.r,a2.z,?_⟩
    intro y p u
    by_cases q : y = x
    · exact .inl (q ▸ t)
    exact (a2.covers y p u).imp_right (List.mem_erase_of_ne q).mpr
  exact safe 2 v (by rw [List.length_erase_of_mem k];omega) (allGifts _ _ wa _ wb)
end MC.Gift

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g : Gate} {x y : Mask}
open MC.Gift (Reach pairs1 pairs2)
open TwoHoles (aux2 in12)

private def H (F : List Gate) := (F.filter pure2).map fun g => TwoHoles.image (val g)

private theorem count (m : g ∈ F) (c : seeAt 2 (val g) = val g) (n : TwoHoles.image (val g) ≠ 0)
    (t : TwoHoles.image (val g) ∉ MC.Gift.targets) : TwoHoles.image (val g) ∈ H F := by
  have o : val g ∉ primary (col 2) := by
    intro r;apply t
    rw [←show (primary (col 2)).map TwoHoles.image = MC.Gift.targets by native_decide]
    exact List.mem_map_of_mem r
  have v : val g &&& in12 ≠ 0 := by
    unfold TwoHoles.image nib at n;unfold in12 stripe;bv_decide
  have q : Triple.quiet (val g) := by
    unfold seeAt at c
    have off : Lens.window 2 &&& (stripe 0 ||| stripe 3 ||| stripe 7) = 0 := by decide
    simp only [Triple.quiet,Triple.act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',
      bne_eq_false_iff_eq,beq_iff_eq]
    bv_decide
  have a : aux2 g := Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨q,bne_iff_ne.mpr v⟩,by simpa using o⟩
  exact List.mem_map_of_mem (List.mem_filter.mpr
    ⟨m,Bool.and_eq_true_iff.mpr ⟨a,beq_iff_eq.mpr c⟩⟩)

private theorem counted {u : MC.Gift.Val} (m : g ∈ F) (c : seeAt 2 (val g) = val g)
    (i : TwoHoles.image (val g) = u) (t : u ∈ pairs1 ∨ u ∈ pairs2) : u ∈ H F := by
  have z := (show ∀ y ∈ pairs1 ++ pairs2, y ≠ 0 ∧ y ∉ MC.Gift.targets by decide)
    u (List.mem_append.mpr t)
  rw [←i] at z ⊢
  exact count m c z.1 z.2

theorem sixPure (p : Valid F) (s : Plan88 F) (m : 2 ∈ affected F) (z : 2 ∉ branchBlocks F) :
    6 ≤ (F.filter pure2).length := by
  obtain ⟨⟨i,mi,a,wa,_,ci,ai⟩,⟨j,mj,b,wb,_,cj,bj⟩⟩ := stages2 p s
  have ma := counted mi ci ai (.inl wa)
  have mb := counted mj cj bj (.inr wb)
  obtain ⟨d,exit⟩ := twoLocalExit p m z
  let t := TwoHoles.image (val d)
  let x : MC.Gift.Val := if t ∈ MC.Gift.targets then t else
    if t ∈ H F ∧ t ≠ a ∧ t ≠ b then t else 227
  have allowed : MC.Gift.Allowed (H F) a b x := by
    unfold x MC.Gift.Allowed
    split
    · exact .inl (by assumption)
    split
    · exact .inr (by assumption)
    exact .inl (by decide)
  letI : MC.Gift.Seed := ⟨x⟩
  have gift : Reach (H F) x := by
    apply MC.Gift.Reach.base
    by_cases n : x = 0
    · rw [n];exact List.mem_cons_self
    have u : MC.Gift.gift = x := if_neg n
    exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl u.symm))
  have seed (k : d ∈ F) (l : seeAt 2 (val d) = val d) (n : t ≠ 0) : Reach (H F) t := by
    by_cases eq : t ∈ MC.Gift.targets
    · simpa [x,eq] using gift
    by_cases u : t = a
    · rw [u];exact MC.Gift.getPair (.inl wa) ma
    by_cases v : t = b
    · rw [v];exact MC.Gift.getPair (.inr wb) mb
    have q : t ∈ H F := count k l n eq
    have r : x = t := by unfold x;rw [if_neg eq,if_pos (And.intro q (And.intro u v))]
    rw [←r];exact gift
  have w (y : Mask) (u : y ∈ wires F) : usedAt F 2 y → seeAt 2 y = y →
      Reach (H F) (TwoHoles.image y) := by
    apply ancestors (P := fun v => usedAt F 2 v → seeAt 2 v = v → Reach (H F) (TwoHoles.image v)) p.ok.1 _ _ u
    · intro a i _ _ _
      have tab : inputs.map TwoHoles.image ⊆ [(0 : BitVec 8),1,2,4,8,16,32,64,128] := by native_decide
      apply MC.Gift.Reach.base
      rcases List.mem_cons.mp (tab (List.mem_map.mpr ⟨a,i,rfl⟩)) with e|b
      · rw [e];exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b)
    intro g k l r used loc
    by_cases n : TwoHoles.image (val g) = 0
    · rw [n];exact .base List.mem_cons_self
    by_cases v : seeAt 2 g.1 ≠ g.1 ∨ seeAt 2 g.2 ≠ g.2
    · have u := exit g k used loc v
      subst g;exact seed k loc n
    have e : TwoHoles.image (val g) = TwoHoles.image g.1 ^^^ TwoHoles.image g.2 := by
      unfold TwoHoles.image val;rw [nibXor,nibXor,BitVec.xor_append]
    obtain ⟨ll,rr⟩ := p.closed _ k _ (by decide : 2 ∈ positions) used
    rw [e];apply MC.Gift.Reach.step (l ll (by grind)) (r rr (by grind))
    rw [←e]
    exact or_iff_not_imp_left.mpr (count k loc n)
  suffices 6 ≤ (H F).length by simpa only [H,List.length_map] using this
  apply MC.Gift.paidSix wa wb ma mb allowed
  intro t u
  rw [←show (primary (col 2)).map TwoHoles.image = MC.Gift.targets by native_decide] at u
  obtain ⟨y,l,rfl⟩ := List.mem_map.mp u
  exact w _ (p.ok.2 _ (RankEdit.over 2 (by decide) l)) (Routes.selected l) (dest (by decide) l)
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
