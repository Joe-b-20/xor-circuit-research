import SecondNine
import GiftCore
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
open Core.Trim TwoGap Triple LastPressure

def image (x : Mask) := nib 2 x ++ nib 1 x
def bank (F : List Gate) := ((F.filter (Joint.used (stage F) 1)) ++
    (F.filter (Joint.used (stage F) 2)) ++ spare F).map fun g => image (val g)

theorem valueBand (p : Valid F) (c : Clean F [5,6,7]) (k : g ∈ F) (m : Triple.quiet (val g))
    (z : image (val g) ≠ 0) (o : val g ∉ primary (col 2)) : image (val g) ∈ bank F := by
  have either : val g &&& stripe 1 ≠ 0 ∨ val g &&& stripe 2 ≠ 0 := by
    unfold image nib at z;unfold stripe;bv_decide
  apply List.mem_map.mpr;refine ⟨g,?_,rfl⟩
  by_cases a : val g ∈ stage F
  · apply List.mem_append.mpr;left;apply List.mem_append.mpr
    have f : ∀ j, val g &&& stripe j ≠ 0 → g ∈ F.filter (Joint.used (stage F) j) := by
      intro j v
      exact List.mem_filter.mpr ⟨k,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr a,bne_iff_ne.mpr v⟩⟩
    exact either.imp (f 1) (f 2)
  apply List.mem_append.mpr;right
  apply List.mem_filter.mpr;refine ⟨k,decide_eq_true ?_⟩
  simp only [Triple.quiet,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at m
  refine ⟨?_,by simp [m.1],by simp [stray,m.2],o⟩
  rintro (v|⟨j,f,d⟩)
  · contradiction
  have e := Physical.inside p (by decide) c k f d
  have u : Lens.window j &&& stripe 1 = 0 ∧ Lens.window j &&& stripe 2 = 0 := by
    simp at f;rcases f with rfl|rfl|rfl <;> decide
  unfold seeAt at e
  bv_decide

theorem freeExit (p : Valid F) (c : Clean F [5,6,7]) (d : Trail.Spot)
    (w : ∀ t b, b ∈ collide F 2 t → b = d) :
    letI : MC.Gift.Seed := ⟨image (val d.2)⟩
    ∀ t ∈ MC.Gift.targets, MC.Gift.Reach (bank F) t := by
  letI : MC.Gift.Seed := ⟨image (val d.2)⟩
  have seed : MC.Gift.Reach (bank F) (image (val d.2)) := by
    apply MC.Gift.Reach.base
    by_cases a : image (val d.2) = 0
    · rw [a];exact List.mem_cons_self
    have u : MC.Gift.gift = image (val d.2) := if_neg a
    exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl u.symm))
  have goal : (primary (col 2)).map image = MC.Gift.targets := by native_decide
  intro t u
  rw [←goal] at u
  obtain ⟨x,l,rfl⟩ := List.mem_map.mp u
  have Q : ∀ y ∈ wires F, usedAt F 2 y → Triple.quiet y → MC.Gift.Reach (bank F) (image y) := by
    intro y m
    apply ancestors (P := fun x => usedAt F 2 x → Triple.quiet x → MC.Gift.Reach (bank F) (image x)) p.ok.1 _ _ m
    · intro a i _ _ _
      have tab : inputs.map image ⊆ [(0 : BitVec 8),1,2,4,8,16,32,64,128] := by native_decide
      apply MC.Gift.Reach.base
      rcases List.mem_cons.mp (tab (List.mem_map.mpr ⟨a,i,rfl⟩)) with e|b
      · rw [e];exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b)
    intro g h left right used q
    have eq : image (val g) = image g.1 ^^^ image g.2 := by
      unfold image val;rw [nibXor,nibXor,BitVec.xor_append]
    by_cases z : image (val g) = 0
    · rw [z];exact .base List.mem_cons_self
    obtain ⟨e,f⟩ := p.closed _ h _ (by decide : 2 ∈ positions) used
    have same : Triple.quiet g.1 = Triple.quiet g.2 := by
      apply Bool.eq_iff_iff.mpr
      simp only [Triple.quiet,act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at q ⊢
      unfold val at q;bv_decide
    by_cases a : Triple.quiet g.1
    · rw [eq];apply MC.Gift.Reach.step (left e a) (right f (same.symm.trans a))
      rw [←eq,←goal]
      by_cases o : val g ∈ primary (col 2)
      · exact .inl (List.mem_map.mpr ⟨_,o,rfl⟩)
      exact .inr (valueBand p c h q z o)
    have wt : Lens.window 2 = 0x06060606 := by decide
    have nx : ∀ y, Triple.quiet y ≠ true → seeAt 2 y ≠ y := by
      intro k v b;apply v
      unfold seeAt at b;rw [wt] at b
      simp only [Triple.quiet,Bool.and_eq_true,Bool.not_eq_true',act,bne_eq_false_iff_eq,beq_iff_eq];unfold Triple.high stripe;bv_decide
    have off (y : Mask) (s : y ∈ stage F) (n : Triple.quiet y ≠ true) : seeAt 2 y = 0 :=
      Classical.byContradiction fun j => nx _ n (Lens.intact (by decide) ((stageInfo p.fr).2.2.1 _ s) j)
    have ns : val g ∉ stage F := by
      intro m
      obtain ⟨r,t⟩ := (stageInfo p.fr).2.2.2.1 g h m
      have b := off _ r a
      have z' := off _ t (fun l => a (same.trans l))
      unfold seeAt at b z';rw [wt] at b z'
      unfold image nib val at z; bv_decide
    have mk := charged (g:=g) (by decide : 2 ∈ positions) used ns
    rw [place,if_neg (by simp [show ¬dropHigh 2 by decide])] at mk
    let U := stripe 0 ||| stripe 3 ||| stripe 7
    have nz : g.1 &&& U ≠ 0 := by
      intro m;apply a;unfold U at m
      simp only [Triple.quiet,Bool.and_eq_true,Bool.not_eq_true',act,bne_eq_false_iff_eq,beq_iff_eq];unfold Triple.high;bv_decide
    obtain ⟨r,b⟩ := Trail.bitOf nz
    have v : val g &&& U = 0 := by
      simp only [Triple.quiet,Bool.and_eq_true,Bool.not_eq_true',act,bne_eq_false_iff_eq,beq_iff_eq] at q
      unfold Triple.high at q;unfold U;bv_decide
    have j : Lens.window 2 &&& U = 0 := by unfold U;decide
    have k : g.2 &&& U = g.1 &&& U := by unfold val at v;bv_decide
    have d2 : (g.2 &&& U).getLsbD r := by rw [k];exact b
    have l : awayAt 2 r := by
      have v := congrArg (fun x : Mask => x.getLsbD r) j
      simp only [BitVec.getLsbD_and,Bool.and_eq_true] at b
      simpa [b.2,awayAt] using v
    have m : (2,g) ∈ collide F 2 r := List.mem_filter.mpr
      ⟨localMem.mpr ⟨h,mk,show block 2 = 2 by decide,l⟩, by
        simp only [BitVec.getLsbD_and,Bool.and_eq_true] at b d2
        exact Bool.and_eq_true_iff.mpr ⟨b.1,d2.1⟩⟩
    have k := w _ _ m
    rw [←k] at seed
    exact seed
  exact Q _ (p.ok.2 _ (RankEdit.over 2 (by decide) l)) (Routes.selected l)
    (List.all_eq_true.mp (by native_decide : (primary (col 2)).all Triple.quiet) _ l)
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
