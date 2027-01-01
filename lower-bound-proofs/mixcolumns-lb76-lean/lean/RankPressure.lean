import MixedRank
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
open MC.Innovations (sums)
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000
variable {F : List Gate} {g : Gate} {x y : Mask}

def noiseWires (F : List Gate) := (F.filter (mixed F)).map val
theorem wireLen (F : List Gate) :
    (noiseWires F).length = (noisyCodes F).length := by simp [noiseWires,noisyCodes]
theorem wireCode (F : List Gate) :
    (noiseWires F).map code = noisyCodes F := by simp [noiseWires,noisyCodes,Function.comp_def]

theorem rankShort (p : Valid F) : 8 ≤
    (Exterior.captured F shortRows).length + (directRows F).length +
      (rankRows (noisyCodes F)).length + (strongSeries (plainCodes F)).length := by
  rw [Nat.add_assoc,← List.length_append (as:=rankRows (noisyCodes F))]
  apply countOfCover p
  intro g j m a b
  cases h : noise g.1
  · have u : code (val g) ∈ goal := by rw [←goals];exact List.mem_map_of_mem m
    have l : code g.1 ^^^ code (val g) = code g.2 := by unfold val;rw [codeXor];bv_decide
    have r : code g.2 ^^^ code (val g) = code g.1 := by unfold val;rw [codeXor];bv_decide
    obtain ⟨d,e⟩ := Flow.parents p j
    have v := (noiseSame m).symm.trans h
    rw [List.mem_append]
    rcases easyPlain p d a h with k|⟨k,n⟩ <;> rcases easyPlain p e b v with w|⟨w,i⟩
    · exact .inl (directEasy p m j k w)
    · exact .inr (.inr (strongHitSeries w i u (by rw [r];exact easyAvail p k)))
    · exact .inr (.inr (strongHitSeries k n u (by rw [l];exact easyAvail p w)))
    right;right;unfold val at u ⊢;rw [codeXor] at u ⊢
    exact strongPairSeries k w u
  obtain ⟨d,e⟩ := Flow.parents p j
  have u : code (val g) ∈ goal := by rw [←goals];exact List.mem_map_of_mem m
  right;apply List.mem_append_left;unfold val at u ⊢;rw [codeXor] at u ⊢
  exact rankMem (noisy p d a h) (noisy p e b ((noiseSame m).symm.trans h)) u

theorem forceTight (p : Valid F) (l : F.length ≤ 76) (s : Plan88 F)
    (d : 2 ≤ (F.filter pure2).length)
    (n : 6 ≤ (F.filter pure2).length + (F.filter (mixed F)).length) :
    (F.filter pure2).length = 2 ∧ (noisyCodes F).length = 4 ∧
    (rankRows (noisyCodes F)).length = 4 ∧ (plainCodes F).length = 2 ∧
    (Exterior.captured F shortRows).length = 0 ∧ (directRows F).length = 0 := by
  obtain ⟨f,c,u,_⟩ := forceFour p.ok l s
  have q : 8 + (directRows F).length ≤ Joint.paid F 4 + Joint.paid F 5 + Joint.paid F 6 :=
    fedDirectBound p s f
  have r := fedLower p s f
  have k := countNoise F
  have e : (noisyCodes F).length = (F.filter (mixed F)).length := List.length_map _
  have := branchBill p
  have := visiblePartition F
  have := (Exterior.table p.ok).2
  have h := rankShort p
  have a := strongBound (plainCodes F) (by omega)
  have y := rankBound (noisyCodes F)
  have x : shortCost (Exterior.captured F shortRows).length = 0 := by
    unfold shortCost at *
    repeat' first | omega | split at *
  have z : (Exterior.captured F shortRows).length = 0 := by
    unfold shortCost at x
    repeat' first | omega | split at x
  omega
