import SpecialRank
import SideDef

namespace MC.Cut.Strip.Fold.Triad.Triple
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

variable {F : List Gate} {x : Mask} {g : Gate}

def terminal (g : Gate) := live g &&
  ((nib 3 (val g) == 0 && MC.Side.targets.contains (face 0 (val g))) ||
   (nib 0 (val g) == 0 && MC.Side.targets.contains (face 3 (val g))))

private def three : Code Mask where
  key x := x &&& (stripe 0 ||| stripe 3 ||| stripe 7)
  blank := 0
  cancel := by intro x y;bv_decide

private def wanted (x : Mask) := act x &&
  ((nib 3 x == 0 && MC.Side.targets.contains (face 0 x)) ||
   (nib 0 x == 0 && MC.Side.targets.contains (face 3 x)))

private def projected := (outputs.map three.key).filter wanted

private theorem threeTargets :
    projected.length = 16 ∧ projected.Nodup ∧
    (projected.all fun y => y != three.blank && !(inputs.map three.key).contains y) := by
  native_decide

private theorem convert (h : three.mix g) (m : wanted (three.key (val g))) :
    terminal g := by
  obtain ⟨⟨a,b⟩,_⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
  have q (x) (hx : three.lit x) : quiet x = false := by
    simp only [Code.lit,three,decide_eq_true_eq] at hx
    simp [quiet,act,high]
    bv_decide
  have eq (x) : wanted (three.key x) = wanted x := by
    have h1 : act (three.key x) = act x := by unfold act three;dsimp;bv_decide
    have h2 : nib 0 (three.key x) = nib 0 x ∧ nib 3 (three.key x) = nib 3 x ∧
        nib 7 (three.key x) = nib 7 x := by
      simp only [three,nib,stripe]
      bv_decide
    simp only [wanted,h1,face,h2.1,h2.2.1,h2.2.2]
  rw [eq] at m
  simpa [terminal,live,feed,q _ a,q _ b,wanted] using m

/-- The sixteen distinct target signatures on stripes 0, 3, and 7 each
need a gate with two nonzero projected operands. -/
theorem sixteen (p : Routes.Valid F) : 16 ≤ (F.filter terminal).length := by
  obtain ⟨n,nd,non⟩ := threeTargets
  have cover : projected ⊆ (F.filter terminal).map (fun g => three.key (val g)) := by
    intro x m
    have ok := List.all_eq_true.mp non _ m
    simp only [Bool.and_eq_true, bne_iff_ne] at ok
    obtain ⟨a,b⟩ := ok
    have no : x ∉ inputs.map three.key := by simpa using b
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    obtain ⟨z,oz,rfl⟩ := List.mem_map.mp u
    obtain ⟨g,d,e⟩ := List.mem_map.mp (three.first p.ok.1 (p.ok.2 _ oz) a no)
    obtain ⟨mg,hit⟩ := List.mem_filter.mp d
    exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨mg,convert hit (e.symm ▸ v)⟩,e⟩
  have h := subLen nd cover
  rwa [List.length_map,n] at h

end MC.Cut.Strip.Fold.Triad.Triple
