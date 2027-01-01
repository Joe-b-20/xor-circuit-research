import BranchTwo
import MixBranch
import MixedCodes
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
set_option maxHeartbeats 700000
set_option maxRecDepth 15000
variable {F : List Gate} {g : Gate} {x y : Mask}

def noise (x : Mask) := (x &&& (stripe 1 ||| stripe 2) != 0)
def plain (F : List Gate) (g : Gate) := outside F g && !noise (val g)
def noisyCodes (F : List Gate) := (F.filter (mixed F)).map (fun g => code (val g))
def plainCodes (F : List Gate) := (F.filter (plain F)).map (fun g => code (val g))

theorem countNoise (F : List Gate) :
    (noisyCodes F).length + (plainCodes F).length = (F.filter (outside F)).length := by
  simp only [noisyCodes,plainCodes,List.length_map]
  suffices ∀ G : List Gate, (G.filter (mixed F)).length + (G.filter (plain F)).length =
      (G.filter (outside F)).length from this F
  intro G
  induction G with
  | nil => rfl
  | cons g G ih =>
    have e : mixed F g = (outside F g && noise (val g)) := rfl
    simp only [List.filter_cons,e]
    cases f : outside F g <;> cases h : noise (val g) <;>
      simp only [plain,f,h,Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_and,
        Bool.false_eq_true,if_true,if_false,List.length_cons] <;> omega

theorem noiseSame (m : val g ∈ shortRows) : noise g.1 = noise g.2 := by
  have h : val g &&& (stripe 1 ||| stripe 2) = 0 :=
    beq_iff_eq.mp (List.all_eq_true.mp (show shortRows.all fun a =>
      a &&& (stripe 1 ||| stripe 2) == 0 by native_decide) _ m)
  unfold noise; unfold val at h;bv_decide

theorem noiseZero (p : Valid F) (s : x ∈ stage F) (h : noise x) : code x = 0 := by
  have t := (stageInfo p.fr).2.2.1 x s
  have a := t 4 (by decide)
  have b := t 5 (by decide)
  have c := t 6 (by decide)
  unfold localTo stripe nib at a b c
  unfold noise stripe at h;unfold code nib;bv_decide

theorem noisy (p : Valid F) (a : x ∈ wires F) (q : Triple.quiet x) (h : noise x) :
    code x ∈ noisyCodes F ∨ code x = 0 := by
  by_cases z : code x = 0
  · exact .inr z
  have n : x ∉ stage F := fun s => z (noiseZero p s h)
  have r : x ∉ shortRows := fun s => (show noise x ≠ false by simp [h]) (show noise x = false from
    beq_iff_eq.mp (List.all_eq_true.mp (show shortRows.all fun a => noise a == false
      by native_decide) _ s))
  have u : x &&& (stripe 4 ||| stripe 5 ||| stripe 6) ≠ 0 := by
    intro j; apply z; unfold code nib; unfold stripe at j; bv_decide
  rcases List.mem_append.mp a with t|t
  · obtain ⟨g,m,rfl⟩ := List.mem_map.mp t
    have o : outside F g := by simp [outside,q,n,r];exact u
    have d : g ∈ F.filter (mixed F) := List.mem_filter.mpr ⟨m,Bool.and_eq_true_iff.mpr ⟨o,h⟩⟩
    exact .inl (List.mem_map_of_mem d)
  exact (n ((stageInfo p.fr).1 t)).elim

theorem easyPlain (p : Valid F) (a : x ∈ wires F) (q : Triple.quiet x) (h : noise x = false) :
    easy F x ∨ (code x ∈ plainCodes F ∧ code x ≠ 0) := by
  by_cases e : easy F x
  · exact .inl e
  have n : x ∉ stage F := fun s => e (.inl s)
  have r : x ∉ shortRows := fun s => e (.inr (.inl s))
  have z : code x ≠ 0 := fun s => e (.inr (.inr s))
  have u : x &&& (stripe 4 ||| stripe 5 ||| stripe 6) ≠ 0 := by
    intro j; apply z; unfold code nib; unfold stripe at j; bv_decide
  rcases List.mem_append.mp a with t|t
  · obtain ⟨g,m,rfl⟩ := List.mem_map.mp t
    have o : outside F g := by simp [outside,q,n,r];exact u
    have d : g ∈ F.filter (plain F) := List.mem_filter.mpr ⟨m,by simp [plain,o,h]⟩
    exact .inr ⟨List.mem_map_of_mem d,z⟩
  exact (n ((stageInfo p.fr).1 t)).elim

theorem mixedRows (p : Valid F) (m : val g ∈ shortRows) (j : g ∈ F)
    (a : Triple.quiet g.1) (b : Triple.quiet g.2) :
    val g ∈ directRows F ∨ code (val g) ∈ packed (noisyCodes F) ++ series (plainCodes F) := by
  have u : code (val g) ∈ goal := by rw [←goals];exact List.mem_map_of_mem m
  have l : code g.1 ^^^ code (val g) = code g.2 := by unfold val;rw [codeXor];bv_decide
  have r : code g.2 ^^^ code (val g) = code g.1 := by unfold val;rw [codeXor];bv_decide
  obtain ⟨d,e⟩ := Flow.parents p j
  rw [List.mem_append]
  cases h : noise g.1
  · have v := (noiseSame m).symm.trans h
    rcases easyPlain p d a h with k|⟨k,n⟩ <;> rcases easyPlain p e b v with w|⟨w,i⟩
    · exact .inl (directEasy p m j k w)
    · exact .inr (.inr (hitSeries w i u (by rw [r];exact easyAvail p k)))
    · exact .inr (.inr (hitSeries k n u (by rw [l];exact easyAvail p w)))
    right;right;unfold val at u ⊢;rw [codeXor] at u ⊢
    exact pairSeries k w u
  have v := (noiseSame m).symm.trans h
  right;left;unfold val at u ⊢;rw [codeXor] at u ⊢
  exact memPacked (noisy p d a h) (noisy p e b v) u

theorem twoMixedPrice (p : Valid F) (s : Plan88 F) (n : 2 ≤ (F.filter (mixed F)).length) :
    12 ≤ Joint.paid F 4 + Joint.paid F 5 + Joint.paid F 6 +
      (F.filter (outside F)).length + shortCost (Exterior.captured F shortRows).length := by
  have q : 7 + (directRows F).length ≤ Joint.paid F 4 + Joint.paid F 5 + Joint.paid F 6 :=
    directBound p s
  have k := countNoise F
  have l : 2 ≤ (noisyCodes F).length := by simpa [noisyCodes] using n
  apply Nat.le_of_not_gt;intro t
  have u : (noisyCodes F).length ≤ 4 := by omega
  have w := boundPacked _ l u
  have h := countOfCover p _ (fun _ j m => mixedRows p m j)
  rw [List.length_append] at h
  have a := bound (plainCodes F)
  unfold shortCost at t
  split at w <;> try split at w
  all_goals split at a <;> repeat' first | omega | split at t
end MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
