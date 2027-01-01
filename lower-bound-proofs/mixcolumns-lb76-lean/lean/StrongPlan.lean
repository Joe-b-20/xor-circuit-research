import TrianglePacking
import StrongCodes
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
set_option maxHeartbeats 700000
set_option maxRecDepth 15000
variable {F : List Gate} {g : Gate} {x y : Mask}
theorem strongerRows (p : Valid F) (m : val g ∈ shortRows) (j : g ∈ F)
    (a : Triple.quiet g.1) (b : Triple.quiet g.2) :
    val g ∈ directRows F ∨ code (val g) ∈ edges (0 :: noisyCodes F) ++ strongSeries (plainCodes F) := by
  have u : code (val g) ∈ goal := by rw [←goals];exact List.mem_map_of_mem m
  have l : code g.1 ^^^ code (val g) = code g.2 := by unfold val;rw [codeXor];bv_decide
  have r : code g.2 ^^^ code (val g) = code g.1 := by unfold val;rw [codeXor];bv_decide
  obtain ⟨d,e⟩ := Flow.parents p j
  rw [List.mem_append]
  cases h : noise g.1
  · have v := (noiseSame m).symm.trans h
    rcases easyPlain p d a h with k|⟨k,n⟩ <;> rcases easyPlain p e b v with w|⟨w,i⟩
    · exact .inl (directEasy p m j k w)
    · exact .inr (.inr (strongHitSeries w i u (by rw [r];exact easyAvail p k)))
    · exact .inr (.inr (strongHitSeries k n u (by rw [l];exact easyAvail p w)))
    right;right;unfold val at u ⊢;rw [codeXor] at u ⊢
    exact strongPairSeries k w u
  have v := (noiseSame m).symm.trans h
  right;left;unfold val at u ⊢;rw [codeXor] at u ⊢
  exact memEdges (List.mem_cons.mpr (noisy p d a h).symm)
    (List.mem_cons.mpr (noisy p e b v).symm) u

theorem fedLower (p : Valid F) (s : Plan88 F) (f : Zones.feeds (MC.Cut.book 7 (stage F))) :
    8 ≤ Joint.paid F 4 + Joint.paid F 5 + Joint.paid F 6 := by
  obtain ⟨P,rfl,t,e⟩ := s
  exact ((Bundle.Stage.paidFacts t (Nat.le_of_eq e)).2.2.2.2.2.2.2.2.1 f).2

theorem fedMixed (p : Valid F) (s : Plan88 F) (f : Zones.feeds (MC.Cut.book 7 (stage F)))
    (n : 2 ≤ (F.filter (mixed F)).length) :
    13 ≤ Joint.paid F 4 + Joint.paid F 5 + Joint.paid F 6 +
      (F.filter (outside F)).length + shortCost (Exterior.captured F shortRows).length := by
  have q : 7 + (directRows F).length ≤ Joint.paid F 4 + Joint.paid F 5 + Joint.paid F 6 :=
    directBound p s
  have r := fedLower p s f
  have k := countNoise F
  have l : 2 ≤ (noisyCodes F).length := by simpa [noisyCodes] using n
  apply Nat.le_of_not_gt;intro t
  have u : (noisyCodes F).length ≤ 4 := by omega
  have w := boundEdges _ l u
  have h := countOfCover p _ (fun _ j m => strongerRows p m j)
  rw [List.length_append] at h
  have a := strongBound (plainCodes F) (by omega)
  unfold shortCost at t
  repeat' first | omega | split at t
theorem intoStrongSeries (p : Valid F) (m : val g ∈ shortRows) (j : g ∈ F)
    (a : Triple.quiet g.1) (b : Triple.quiet g.2) :
    val g ∈ directRows F ∨ code (val g) ∈ strongSeries (codes F) := by
  have u : code (val g) ∈ goal := by rw [←goals];exact List.mem_map_of_mem m
  have l : code g.1 ^^^ code (val g) = code g.2 := by unfold val;rw [codeXor];bv_decide
  have r : code g.2 ^^^ code (val g) = code g.1 := by unfold val;rw [codeXor];bv_decide
  obtain ⟨d,e⟩ := Flow.parents p j
  rcases easyOr p d a with k|⟨k,n⟩ <;> rcases easyOr p e b with w|⟨w,h⟩
  · exact .inl (directEasy p m j k w)
  · exact .inr (strongHitSeries w h u (by rw [r];exact easyAvail p k))
  · exact .inr (strongHitSeries k n u (by rw [l];exact easyAvail p w))
  right;unfold val at *;rw [codeXor] at u ⊢
  exact strongPairSeries k w u

theorem fedCharge (p : Valid F) (s : Plan88 F) (f : Zones.feeds (MC.Cut.book 7 (stage F))) :
    12 ≤ Joint.paid F 4 + Joint.paid F 5 + Joint.paid F 6 +
      (F.filter (outside F)).length + shortCost (Exterior.captured F shortRows).length := by
  have q : 7 + (directRows F).length ≤ Joint.paid F 4 + Joint.paid F 5 + Joint.paid F 6 :=
    directBound p s
  have r := fedLower p s f
  apply Nat.le_of_not_gt;intro t
  have h := countOfCover p _ (fun _ j m => intoStrongSeries p m j)
  have e : (codes F).length = (F.filter (outside F)).length := List.length_map _
  have a := strongBound (codes F) (by omega)
  unfold shortCost at t
  repeat' first | omega | split at t

end MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical Exterior
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
noncomputable section
variable {F : List Gate}

theorem forceFour (ok : Computes F) (l : F.length ≤ 76) (s : Plan88 F) :
    Zones.feeds (MC.Cut.book 7 (stage F)) ∧
    34 + over F ≤ (F.filter charged).length ∧
    (F.filter pure2).length + over F + (if (Exterior.boundary F).contains 4 then 1 else 0) ≤ 4 ∧
    Joint.paid F 1 + Joint.paid F 2 + over F + (if (Exterior.boundary F).contains 4 then 1 else 0) ≤ 4 := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  obtain ⟨f,c,_⟩ := forceFeed ok l s
  have := ShortCover.fedCharge p s f
  have := branchBill p
  have := generalBranchBill p
  have := visiblePartition F
  have := (Exterior.table p.ok).2
  exact ⟨f,c,by omega,by omega⟩

#print axioms forceFour
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
