import HighRelease
import Witness
namespace MC.Cut.Strip.Fold.Triad.LocalSeven
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Triple (act)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

/-- The subproblem consists of the four rows at output position 7.
    All original inputs are available, and intermediate reuse is free. -/
def Rows (F : List Gate) : Prop := wellFormed F ∧ primary (col 7) ⊆ wires F

theorem lower {F : List Gate} (ok : Rows F) : 12 ≤ F.length := by
  let P : Bundle.Plan := ⟨[],fun i => if i = 7 then F else MC.witness⟩
  have present (i : Nat) : inputs ⊆ Bundle.supply P i :=
    fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have v : Bundle.Valid P := by
    refine ⟨rfl,True.intro,?_,?_⟩
    · intro i _
      apply Ripple.fromInputs _ (present i)
      change wellFormed (if i = 7 then F else MC.witness)
      split
      · exact ok.1
      exact MC.correct88.1
    intro i m
    have w : primary (col i) ⊆ wires (P.run i) := by
      by_cases z : i = 7
      · subst i;exact ok.2
      have a : P.run i = MC.witness := if_neg z
      rw [a]
      exact List.Subset.trans (RankEdit.over _ m) MC.correct88.2
    intro x k
    exact List.mem_append.mpr ((List.mem_append.mp (w k)).imp_right (fun q => present i q))
  have a := (Bundle.Stage.linkCost v (i:=7) (by decide)).2.1
  have b : Bundle.Stage.gain P 6 ≤ 0 :=
    (Bundle.Stage.charge v (i:=6) (by decide)).1
  change 12 ≤ F.length + 0 + Bundle.Stage.gain P 6 at a
  omega

private def h (i : Nat) := bitAt i 7
private def v (i : Nat) := bitAt i 6

/-- The same twelve operations work with three substituted inputs. -/
def body (a b c : Mask) : List Gate :=
  let e0 := v 0 ^^^ b
  let e1 := v 1 ^^^ c
  let e2 := v 2 ^^^ h 3
  let e3 := v 3 ^^^ a
  [(v 0,b),(v 1,c),(v 2,h 3),(v 3,a),
   (e1,h 3),(e0,e1 ^^^ h 3),(e2,a),(e1,e2 ^^^ a),
   (e2,b),(e3,e2 ^^^ b),(e0,h 2),(e3,e0 ^^^ h 2)].reverse

def direct := body (h 0) (h 1) (h 2)
def mixed :=
  let x := MC.unit 0
  body (h 0 ^^^ x) (h 1 ^^^ x) (h 2 ^^^ x) ++ [(h 2,x),(h 1,x),(h 0,x)]

private theorem rowTest {F : List Gate} (w : wellFormed F)
    (e : (primary (col 7)).all (wires F).contains) : Rows F :=
  ⟨w,fun _ m => List.contains_iff_mem.mp (List.all_eq_true.mp e _ m)⟩

theorem optimum : (∃ F, Rows F ∧ F.length = 12) ∧ (∀ F, Rows F → 12 ≤ F.length) :=
  ⟨⟨direct,rowTest (F:=direct) (by native_decide) (by native_decide),by native_decide⟩,fun _ p => lower p⟩

/-- Four cancellations can occur within three gates of the exact local
    minimum. All four are on the final gates, with no inactive even offset. -/
theorem control : Rows mixed ∧ mixed.length = 15 ∧ stage mixed = inputs ∧
    (∀ x ∈ wires mixed, ¬act x → nib 7 x ≠ 0 → TwoGap.Shear.odd x) ∧
    Exterior.HighReleases mixed := by
  refine ⟨rowTest (F:=mixed) (by native_decide) (by native_decide),by native_decide,by native_decide,?_,?_⟩
  · intro x m
    have b : (wires mixed).all (fun w => decide (¬act w → nib 7 w ≠ 0 → TwoGap.Shear.odd w)) :=
      by native_decide
    exact of_decide_eq_true (List.all_eq_true.mp b _ m)
  intro z hz
  have table : ∀ z ∈ ([14,13,11,7] : List Nib), ∃ g ∈ mixed, val g ∈ primary (col 7) ∧
      ¬act (val g) ∧ act g.1 ∧ act g.2 ∧ nib 7 (val g) = z := by native_decide
  obtain ⟨g,m,t,a,b,c,d⟩ := table z hz
  exact ⟨g,m,decide_eq_true (.inl ⟨_,t,.here⟩),a,b,c,d⟩

theorem noFourGateSaving : ¬∃ F, Rows F ∧ F.length + 4 ≤ mixed.length := by
  rintro ⟨F,p,n⟩
  have := lower p
  have := control.2.1
  omega

end MC.Cut.Strip.Fold.Triad.LocalSeven
