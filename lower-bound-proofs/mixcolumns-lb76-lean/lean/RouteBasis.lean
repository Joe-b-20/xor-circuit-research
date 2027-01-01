import RouteCombined
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 4400000
set_option maxRecDepth 11000
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
noncomputable section
open Classical
theorem toStage (p : Valid F) (t : (F.filter (active3 F)).length + (F.filter (join3 F)).length = area3 F + size F 3) (u : g ∈ F) (v : (join3 F) g) : incoming g ∈ stage F := by
  obtain ⟨⟨⟨a,_⟩,b⟩,_⟩ := (show ((usedAt F 3 (val g) ∧ image (val g) ≠ 0) ∧
       (image g.1 = 0 ∨ image g.2 = 0)) ∧ incoming g ≠ 0 by
    simpa only [join3,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] using v)
  obtain ⟨l,r⟩ := p.closed _ u _ (by decide) a

  have pure (x : Mask) (h : x ∈ wires F) (k : usedAt F 3 x) (w : image x = 0)
      (n : x &&& stripe 2 ≠ 0) : x &&& stripe 2 ∈ stage F := by
    have m := allCounted p t h k w
    have e : nib 2 x ≠ 0 := fun z => n (by simpa using extract 2 (by decide) x 0 (z.trans (nib0 2).symm))
    rw [show x &&& stripe 2 = x from (stageInfo p.fr).2.2.1 _ m 2 (by decide) e]
    exact m
  have n := bne_iff_ne.mp (Bool.and_eq_true_iff.mp v).2
  rw [incoming] at n ⊢;split at n
  next a =>
    rw [if_pos a]
    exact pure _ (allWires p.ok.1 u (by simp [eqn])) l (beq_iff_eq.mp a) n
  next a =>
    rw [if_neg a]
    exact pure _ (allWires p.ok.1 u (by simp [eqn])) r (b.resolve_left fun q => a (beq_iff_eq.mpr q)) n

open Zones (readTriple feedsUp feeds tripleTest possible feedPrice feedStep)
theorem lowBasis (p : Valid F) (t : (F.filter (active3 F)).length + (F.filter (join3 F)).length = area3 F + size F 3) (j : (F.filter (join3 F)).length = 3) :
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
    exact booked _ (toStage p t d e)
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
open Back
theorem highBasis (p : Valid F) (zero : delta F 3 = 0) :
    feeds (book 7 (stage F)) := by
  obtain ⟨Q,w,o,l⟩ := groupRun p (j:=3) (by decide)
  have r := (boxInfo (stage F) 3 F).2.1
  rw [if_neg (by decide)] at r
  rw [r] at w o
  have b := feedPrice (j:=3) (by decide) (purePlus p.fr) w o (Nat.le_of_eq l)
    (by decide) (by
      rw [delta,show billAt 3 = 17 by decide,feeAt,if_neg (by decide),if_neg (by decide)] at zero
      rw [bookUnit,bookUnit];omega)
  rw [bookUnit] at b
  exact b
end
end MC.Cut.Strip.Routes
