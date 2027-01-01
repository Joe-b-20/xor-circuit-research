import LensRescue
namespace MC.Cut.Strip.Lens
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G T : List Gate} {i j k : Nat} {x y : Mask} {g : Gate} {I J : Word}

variable {t : Nat} {h : Gate}
theorem losesTwo (p : Valid F) (q : Pivot F t h) (u : entry F t i h) :
    2 ≤ saving F (neededAt t h) := by
  obtain ⟨j,g,m,v,a,z,_,n⟩ := nextUse p u q.active
  refine double u.1 u.2.1 ?_ m v ?_ (fun e => n (congrArg Prod.snd e))
  · intro b
    simp only [neededAt,Bool.and_eq_true,bne_iff_ne] at b
    exact b.1.1 (changeZero q u.2.2.1)
  intro b
  simp only [neededAt,Bool.and_eq_true,bne_iff_ne] at b
  have e := changeZero q a
  rcases z with z|z
  · rw [z] at e;exact b.1.2 e
  rw [z] at e;exact b.2 e

/-- Any repeated charge forces a two-unit gap above the routed minimum.
Two distinct entry gates lose both charges by ordinary projection. A lone
entry gate and a consumer lose both charges by linear substitution. -/
theorem ninety (p : Valid F) (a : 0 < repeats F) : 90 ≤ routedCost F := by
  obtain ⟨t,i,h,u,v⟩ := startBit p a
  by_cases y : ∀ j g, entry F t j g → g = h
  · have q : Pivot F t h := ⟨v,y⟩
    have := losesTwo p q u
    have := shiftedPrice p q
    omega
  obtain ⟨j,b⟩ := Classical.not_forall.mp y
  obtain ⟨g,n⟩ := Classical.not_forall.mp b
  obtain ⟨e,z⟩ := Classical.not_imp.mp n
  have d := double e.1 e.2.1 (lostEntry p e) u.1 u.2.1 (lostEntry p u)
    (fun e => z (congrArg Prod.snd e))
  have := price p;omega

theorem transfer (p : Valid F) (v : F.length ≤ 87) :
    90 + absent F ≤ F.length + repeats F := by
  have a := Routes.balance F
  have b := route88 p
  have := ninety p (by omega);omega

theorem twoMore88 (p : Valid F) (a : repeats F ≤ absent F + 2) : 88 ≤ F.length := by
  apply Nat.le_of_not_gt;intro u
  have := transfer p (by omega);omega

theorem edgeFound (p : Valid F) (v : F.length ≤ 87) :
    ∃ g ∈ F, 1 < loadAt F g ∧ touches F g := by
  apply Classical.byContradiction;intro n
  have z : copies F = 0 := by
    apply zeros;intro x m
    obtain ⟨g,l,rfl⟩ := List.mem_map.mp m
    have b : loadAt F g ≤ 1 := Nat.le_of_not_gt (fun a => n ⟨g,l,a,atEdge p g l a⟩)
    unfold excess;omega
  have := lower p;omega

theorem packageBound (h : Computes G) (v : G.length ≤ 87) :
    ∃ F, F.Sublist G ∧ wires G ⊆ wires F ∧ Valid F ∧ 76 ≤ F.length ∧
      90 ≤ routedCost F ∧ 90 + absent F ≤ F.length + repeats F ∧
      88 + blanks F + roots F ≤ F.length + repeats F ∧
      88 + blanks F ≤ F.length + copies F ∧ copies F ≤ links F ∧
      88 + absent (Zones.rebuild F outputs) + Zones.blanks F ≤ F.length + Zones.copies F ∧
      ∃ g ∈ F, 1 < loadAt F g ∧ touches F g := by
  obtain ⟨F,s,w,r,l⟩ := reduce h.1
  have p : Valid F := ⟨⟨w,fun x m => l (h.2 _ m)⟩,r⟩
  have a := Nat.le_trans s.length_le v
  have b := transfer p a
  have t := Routes.balance F
  exact ⟨F,s,l,p,MC.unrestricted76 p.ok,by omega,b,bound p,lower p,(linkLimit p).1,
    rebuilt88 p.ok,edgeFound p a⟩

theorem exactCase : MC.Optimal88 ↔
    ∀ F, Valid F → 90 ≤ routedCost F → 88 + blanks F ≤ F.length + copies F →
    (∃ g ∈ F, 1 < loadAt F g ∧ touches F g) → 88 ≤ F.length := by
  constructor
  · exact fun t F p _ _ _ => t.2 F p.ok
  intro k
  refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt;intro v
  obtain ⟨F,s,_,p,_,b,_,_,l,_,_,z⟩ := packageBound h (by omega)
  have := k _ p b l z
  have := s.length_le;omega
#print axioms ninety
#print axioms packageBound
#print axioms twoMore88

end
end MC.Cut.Strip.Lens
