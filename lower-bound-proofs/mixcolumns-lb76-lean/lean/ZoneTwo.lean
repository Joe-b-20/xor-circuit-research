import ZoneFeed
namespace MC.Cut.Strip.Zones
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}

theorem toStage (p : Local F) (u : g ∈ F) (v : join3 g) : incoming g ∈ stage F := by
  obtain ⟨⟨⟨a,_⟩,b⟩,_⟩ := (show ((insideZone 3 (val g) ∧ image (val g) ≠ 0) ∧
       (image g.1 = 0 ∨ image g.2 = 0)) ∧ incoming g ≠ 0 by
    simpa only [join3,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] using v)
  obtain ⟨l,r⟩ := p.closed _ u _ (by decide) a
  have pure (x : Mask) (h : x ∈ wires F) (k : insideZone 3 x) (w : image x = 0) :
      x &&& stripe 2 ∈ stage F := by
    have d : x &&& stripe 2 = x ∧ insideZone 2 x := by
      simp only [insideZone,beq_iff_eq,show footprint 2 = 0x06060606 by decide,
        show footprint 3 = 0x8c8c8c8c by decide] at k ⊢
      unfold image stripe at w;unfold stripe;bv_decide
    rw [d.1]
    have z := confinedPair p.ok.1 p.fr h (i:=2) (j:=3) (by decide) (by decide)
      (by decide) (confined p (by decide) d.2) (confined p (by decide) k)
    have e := (boxInfo (stage F) 3 F).2.1
    rw [if_neg (by decide)] at e
    rwa [e] at z
  rw [incoming];split
  next t => exact pure _ (allWires p.ok.1 u (by simp [eqn])) l (beq_iff_eq.mp t)
  next t => exact pure _ (allWires p.ok.1 u (by simp [eqn])) r (b.resolve_left fun q => t (beq_iff_eq.mpr q))

theorem readTriple {a b c : Mask} (m : x ∈ sums [a,b,c]) :
    nib 2 x ∈ possible (nib 2 a) (nib 2 b) (nib 2 c) := by
  simp [Innovations.sums] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [possible,nibXor,nib0,BitVec.xor_assoc]

theorem lowBasis (p : Local F) (j : (F.filter join3).length = 3) :
    feeds (book 2 (stage F)) := by
  have k : (inj3 F).length = 3 := by rwa [inj3,List.length_map]
  obtain ⟨a,b,c,m⟩ : ∃ a b c, inj3 F = [a,b,c] := by
    generalize inj3 F = t at k ⊢
    match t with
    | [a,b,c] => exact ⟨a,b,c,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at k
  have all : ∀ x ∈ [a,b,c], inside (nib 2 x) (book 2 (stage F)) := by
    rw [← m];intro x h
    obtain ⟨g,u,rfl⟩ := List.mem_map.mp h
    obtain ⟨d,e⟩ := List.mem_filter.mp u
    exact booked _ (toStage p d e)
  have t := all a (by simp);have q := all b (by simp);have f := all c (by simp)
  apply feedsUp (l:=flag (nib 2 a) ||| flag (nib 2 b) ||| flag (nib 2 c))
  · unfold inside at t q f;rw [BitVec.or_assoc,f,BitVec.or_assoc,q,t]
  have w : [3,6,12] ⊆ possible (nib 2 a) (nib 2 b) (nib 2 c) := by
    have e : ((primary (col 3)).take 3).map (fun x => nib 2 (x &&& stripe 2)) = [3,6,12] ∧
        ((primary (col 3)).take 3).all (fun x => image x != 0) := by native_decide
    rw [←e.1]
    intro z u
    obtain ⟨x,v,rfl⟩ := List.mem_map.mp u
    obtain ⟨d,h⟩ := output3 p (List.mem_of_mem_take v)
    have y := feed3 p d h (bne_iff_ne.mp (List.all_eq_true.mp e.2 _ v))
    rw [m] at y
    exact readTriple y
  exact tripleTest _ _ _ (w (by simp)) (w (by simp)) (w (by simp))
end MC.Cut.Strip.Zones
