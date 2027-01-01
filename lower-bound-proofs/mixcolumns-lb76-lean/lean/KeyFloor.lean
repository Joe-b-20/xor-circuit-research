import ManyKeys
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh
variable {e : Mask}
open MC.Side (Reach)
variable {i j : Nat}
private theorem clear (w : Nib) : w ++ (0 : Nib) ∈ MC.Side.base :=
  (show ∀ y : Nib, y ++ (0 : Nib) ∈ MC.Side.base by native_decide) w

private def reserve (H : List MC.Side.Val) (i j : Nat) (x : Mask) :=
  (nib j x = 0 → Reach H (face i x)) ∧
  ∃ t : Nib, Reach H (t ++ nib i x)

private theorem transfer {H : List MC.Side.Val} (m : face i x ∈ MC.Side.targets ∨ face i x ∈ H)
    (r : ∃ t : Nib, Reach H (t ++ nib i y)) (s : nib i x = nib i y) : Reach H (face i x) := by
  obtain ⟨t,v⟩ := r
  have e : (t ++ nib i y) ^^^ ((t ^^^ nib 7 x) ++ (0 : Nib)) = face i x := by
    unfold face;rw [s];bv_decide
  have h := Reach.step v (.base (clear (t ^^^ nib 7 x))) (by rw [e];exact m)
  rwa [e] at h

theorem linkedFive (p : Valid F) (s : Triple.Pair i j) (u v : Nib)
    (support : ∀ x ∈ wires F, nib i x ≠ 0 → nib j x ≠ 0 → nib j x = u ∨ nib j x = v)
    (z : ∀ x ∈ wires F, ∀ y ∈ wires F, nib i x ≠ 0 → nib j x ≠ 0 →
      nib i y ≠ 0 → nib j y ≠ 0 → nib j x = nib j y → nib i x = nib i y) :
    5 ≤ (F.filter (pureHelper i j)).length := by
  let H := (F.filter (pureHelper i j)).map (fun g => face i (val g))
  have si : i = 0 ∨ i = 3 := s.imp And.left And.left
  have ok (x : Mask) (u : x ∈ wires F) : reserve H i j x := by
    apply ancestors (P:=reserve H i j) p.ok.1 _ _ u
    · intro a m _
      have r : Reach H (face i a) := .base (faceInputs si (List.mem_map.mpr ⟨a,m,rfl⟩))
      exact ⟨fun _ => r,_,r⟩
    intro g m l r
    have both := Flow.parents p m
    have wire : val g ∈ wires F := tailVal (List.mem_map_of_mem m)
    have iv : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
    have jv : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
    by_cases h : nib j (val g) = 0
    · suffices q : Reach H (face i (val g)) from ⟨fun _ => q,_,q⟩
      by_cases b : face i (val g) ∈ MC.Side.base
      · exact .base b
      have active : nib i (val g) ≠ 0 := by intro v;apply b;unfold face;rw [v];exact clear _
      have same : nib j g.1 = nib j g.2 := by bv_decide
      by_cases a : Triple.quiet g.1
      · have tj : nib j g.1 = 0 := (Prod.mk.inj ((quietView s).mp a)).2
        rw [faceVal,faceQuiet si a];simpa using r.1 (same.symm.trans tj)
      by_cases c : Triple.quiet g.2
      · have tj : nib j g.2 = 0 := (Prod.mk.inj ((quietView s).mp c)).2
        rw [faceVal,faceQuiet si c];simpa using l.1 (same.trans tj)
      have allowed : face i (val g) ∈ MC.Side.targets ∨ face i (val g) ∈ H := by
        by_cases d : face i (val g) ∈ MC.Side.targets
        · exact .inl d
        have live_g : Triple.live g := by simp [Triple.live,feed,a,c,faceActive si b]
        have mg : pureHelper i j g := by simp [pureHelper,aux,live_g,b,d,h]
        exact .inr (List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,mg⟩,rfl⟩)
      by_cases v : nib j g.1 = 0
      · rw [faceVal];apply Reach.step (l.1 v) (r.1 (same.symm.trans v))
        rw [←faceVal];exact allowed
      by_cases w : nib i g.1 = 0
      · exact transfer allowed r.2 (by bv_decide)
      by_cases t : nib i g.2 = 0
      · exact transfer allowed l.2 (by bv_decide)
      have d := z _ both.1 _ both.2 w v t (fun q => v (same.trans q)) same
      exact (active (by bv_decide)).elim
    refine ⟨fun d => (h d).elim,?_⟩
    by_cases a : nib i (val g) = 0
    · rw [a];exact ⟨0,.base (clear _)⟩
    by_cases b : nib i g.1 = 0
    · rw [iv,b];simpa using r.2
    by_cases c : nib i g.2 = 0
    · rw [iv,c];simpa using l.2
    by_cases t : nib j g.1 = 0
    · have k : nib j g.2 ≠ 0 := by bv_decide
      rw [z _ wire _ both.2 a h c k (by bv_decide)];exact r.2
    by_cases k : nib j g.2 = 0
    · rw [z _ wire _ both.1 a h b t (by bv_decide)];exact l.2
    have l' := support _ both.1 b t
    have r' := support _ both.2 c k
    have w' := support _ wire a h
    bv_decide
  have need : MC.Side.targets ⊆ (outputs.filter (fun x => nib j x == 0)).map (face i) := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  have all (t) (m : t ∈ MC.Side.targets) : Reach H t := by
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp (need m)
    obtain ⟨v,k⟩ := List.mem_filter.mp u
    exact (ok _ (p.ok.2 _ v)).1 (beq_iff_eq.mp k)
  have := MC.Side.lower H all
  rwa [show H.length = (F.filter (pureHelper i j)).length from List.length_map _] at this
theorem twoKeysImpossible (p : Valid F) (a : (F.filter (own 3)).length ≤ 3)
    (b : (F.filter (own 0)).length ≤ 3) (d : (mixKeys F).length = 2) : False := by
  have s : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  have t : Triple.Pair 3 0 := .inr ⟨rfl,rfl⟩
  obtain ⟨u,v,h⟩ : ∃ u v, mixKeys F = [u,v] := by
    match h : mixKeys F with
    | [u,v] => exact ⟨u,v,rfl⟩
    | [] | [_] | _::_::_::_ => rw [h] at d;simp at d
  have cover (g) (m : g ∈ M F 0 3) : bothLow g = u ∨ bothLow g = v := by
    have e : bothLow g ∈ mixKeys F := MC.Bipolar.mem _ m
    simpa [h] using e
  have ne : u.2 ≠ v.2 := by
    intro e
    have k := ownLow p t [v.2] (by
      intro g m
      have w : g ∈ M F 0 3 := by
        simp only [M,List.mem_filter,Bool.and_eq_true] at m ⊢
        exact ⟨m.1,⟨m.2.1.1,m.2.2⟩,m.2.1.2⟩
      have j : nib 3 (val g) = v.2 := by
        change (bothLow g).2 = v.2
        rcases cover _ w with z|z <;> rw [z]
        exact e
      rw [j];exact nibIncl List.mem_cons_self)
    rw [List.length_singleton] at k
    omega
  have src (x) (m : x ∈ wires F) (l : nib 0 x ≠ 0) (r : nib 3 x ≠ 0) :
      (nib 0 x,nib 3 x) = u ∨ (nib 0 x,nib 3 x) = v := by
    obtain ⟨g,mg,ca,cb,_⟩ := lowSource p s m l r
    rw [←ca,←cb]
    exact cover _ mg
  have k := linkedFive p s u.2 v.2 (by
    intro x m l r
    exact (src _ m l r).imp (congrArg Prod.snd) (congrArg Prod.snd)) (by
    intro x m y n l r g h w
    have f := src _ m l r
    have j := src _ n g h
    rw [w] at f
    rcases f with f|f <;> rcases j with j|j
    · exact (Prod.mk.inj (f.trans j.symm)).1
    · have b₁ := congrArg Prod.snd f
      have b₂ := congrArg Prod.snd j
      exact (ne (b₁.symm.trans b₂)).elim
    · have b₁ := congrArg Prod.snd f
      have b₂ := congrArg Prod.snd j
      exact (ne (b₂.symm.trans b₁)).elim
    exact (Prod.mk.inj (f.trans j.symm)).1)
  have := pureLeOwn s F
  omega

theorem keyFloor (p : Valid F) (a : (F.filter (own 3)).length ≤ 3)
    (b : (F.filter (own 0)).length ≤ 3) :
    9 ≤ (F.filter (own 3)).length + (F.filter (own 0)).length + (mixKeys F).length :=
  (manyKeys p a b).resolve_right (fun h => twoKeysImpossible p a b h.2.2)
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
