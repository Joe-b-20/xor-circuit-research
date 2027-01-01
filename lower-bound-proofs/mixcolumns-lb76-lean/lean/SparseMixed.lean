import OneMixedPrice
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
open TwoGap (M)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F G : List Gate}

private def crossBoth (x : Mask) := nib 0 x != 0 && nib 3 x != 0

private theorem mixed_eq (L : List Gate) :
    ((L.filter charged).map val).filter crossBoth = (M L 0 3).map val := by
  rw [List.filter_map,List.filter_filter]
  have eq : (fun g => (crossBoth ∘ val) g && charged g) =
      fun g => Triple.helper g && nib 0 (val g) != 0 && nib 3 (val g) != 0 := by
    funext g
    by_cases a : nib 0 (val g) = 0
    · simp [a,crossBoth]
    by_cases b : nib 3 (val g) = 0
    · simp [b,crossBoth]
    have u : Triple.act (val g) := by
      simp only [Triple.act,bne_iff_ne,stripe]
      unfold nib at a
      bv_decide
    have a0 : (nib 0 (val g) == 0) = false := beq_eq_false_iff_ne.mpr a
    have b0 : (nib 3 (val g) == 0) = false := beq_eq_false_iff_ne.mpr b
    have a1 : (nib 0 (val g) != 0) = true := bne_iff_ne.mpr a
    have b1 : (nib 3 (val g) != 0) = true := bne_iff_ne.mpr b
    have z : Triple.terminal g = false := by simp only [Triple.terminal,a0,b0,Bool.false_and,Bool.false_or,Bool.and_false]
    simp only [Function.comp_apply,Triple.helper,charged,Seventh.incoming,Triple.live,Triple.feed,crossBoth,a1,b1,u,z,Triple.quiet,Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and,Bool.and_true]
  rw [eq]

private theorem mixedSub (t : ((G.filter charged).map val).Sublist (((F.filter charged).map val).map key)) :
    ((M G 0 3).map val).Sublist (((M F 0 3).map val).map key) := by
  have same : crossBoth ∘ key = crossBoth := by
    funext x
    simp only [Function.comp_apply,crossBoth,(TwoGap.Shear.keyNibs x).1,(TwoGap.Shear.keyNibs x).2.1]
  have k := t.filter crossBoth
  rw [mixed_eq,List.filter_map,same,mixed_eq] at k
  exact k

private theorem distinctTwo {L : Word} (n : 2 ≤ L.length) (d : L.Nodup) :
    ∃ x ∈ L, ∃ y ∈ L, x ≠ y := by
  match L with
  | [] => simp at n
  | [x] => simp at n
  | x::y::ys =>
    exact ⟨x,by simp,y,by simp,fun e => (List.nodup_cons.mp d).1 (by simp [e])⟩

theorem overSparse (ok : Computes F) :
    over F + 33 ≤ (F.filter charged).length ∨
    (over F + 32 = (F.filter charged).length ∧
    12 ≤ (F.filter Triple.helper).length ∧
    ∃ x ∈ ((M F 0 3).map val).map key, ∃ y ∈ ((M F 0 3).map val).map key, x ≠ y) := by
  by_cases c33 : over F + 33 ≤ (F.filter charged).length
  · exact Or.inl c33
  right
  have c32 := overCost32 ok
  refine ⟨by omega,?_⟩
  have run0 : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ v => List.mem_cons_of_mem _ v)
  obtain ⟨H,h,c,_,s⟩ := Core.assembleSub run0 (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  obtain ⟨G,v,r,t⟩ := sub (show Valid H from ⟨h,c⟩)
  have inclG := t.trans (((s.filter charged).map val).map key)
  let Y := inputs.filter (fun x => !Triple.quiet x)
  have eq : Y.map key = Y := by native_decide
  have nd : ((G.filter charged).map val ++ Y).Nodup :=
    List.Nodup.sublist (List.Sublist.append (List.filter_sublist.map val) List.filter_sublist) (MC.Dual.wiresND v.fr)
  have incl : ((G.filter charged).map val ++ Y) ⊆ (base F).map key := by
    change _ ⊆ ((F.filter charged).map val ++ Y).map key
    rw [List.map_append,eq]
    exact (List.Sublist.append (t.trans (((s.filter charged).map val).map key)) (List.Sublist.refl Y)).subset
  have q := countExcess nd incl
  change ((G.filter charged).map val ++ Y).length + over F ≤
    ((F.filter charged).map val ++ Y).length at q
  simp only [List.length_append,List.length_map] at q
  have low : (G.filter charged).length ≤ 32 := by omega
  have := (only32 v low).1
  have := (s.filter Triple.helper).length_le
  refine ⟨by omega,?_⟩
  have enough := TwoGap.Shear.twoMixedAt32 v low
  have unique : ((M G 0 3).map val).Nodup :=
    (List.nodup_append.mp (MC.Dual.wiresND v.fr)).1.sublist (List.filter_sublist.map val)
  obtain ⟨x,hx,y,hy,hxy⟩ := distinctTwo (by rw [List.length_map];exact enough) unique
  exact ⟨x,(mixedSub inclG).subset hx,y,(mixedSub inclG).subset hy,hxy⟩

end MC.Cut.Strip.Fold.Triad.Exterior
