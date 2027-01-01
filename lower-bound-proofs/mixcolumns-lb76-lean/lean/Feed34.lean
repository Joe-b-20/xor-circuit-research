import Seven34
import StageThirteen

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open TwoGap.Shear (odd parity)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

/-- A nonzero flag is a single bit and identifies its nibble. -/
private theorem locateFlag : ∀ a b : Nib, ∀ d : Dict, MC.Cut.flag a ≠ 0 →
    MC.Cut.inside a (MC.Cut.flag b ||| d) → b = a ∨ MC.Cut.inside a d := by
  native_decide

private theorem recoverNib {a : Nib} {I : Word}
    (nz : MC.Cut.flag a ≠ 0) (q : MC.Cut.inside a (MC.Cut.book 7 I)) :
    ∃ x ∈ I, nib 7 x = a := by
  induction I with
  | nil =>
    change MC.Cut.flag a ||| 0 = 0 at q
    rw [show MC.Cut.flag a ||| 0 = MC.Cut.flag a from BitVec.or_zero] at q
    exact (nz q).elim
  | cons y I ih =>
    rcases locateFlag a (nib 7 y) (MC.Cut.book 7 I) nz q with h|h
    · exact ⟨y,List.mem_cons_self,h⟩
    obtain ⟨x,m,e⟩ := ih h
    exact ⟨x,List.mem_cons_of_mem _ m,e⟩

/-- Every feed basis contains two distinct nonzero even labels. -/
private theorem feedPair : ∀ d : Dict, Zones.feeds d →
    ∃ a b : Nib, a ≠ b ∧ a ≠ 0 ∧ b ≠ 0 ∧ parity a = false ∧ parity b = false ∧
      MC.Cut.flag a ≠ 0 ∧ MC.Cut.flag b ≠ 0 ∧
      MC.Cut.inside a d ∧ MC.Cut.inside b d := by native_decide

private theorem stageOff {F : List Gate} (p : Valid F) {x : Mask}
    (m : x ∈ stage F) (n : nib 7 x ≠ 0) : ¬Triple.act x := by
  have h := (stageInfo p.fr).2.2.1 _ m 7 (by decide) n
  change x &&& stripe 7 = x at h
  intro u
  simp only [Triple.act,bne_iff_ne] at u
  unfold stripe at h u
  exact u (by bv_decide)

/-- The feed condition on the single-position stage already gives the
    two additional inactive keys, independent of the costs of the runs. -/
theorem stageFeed34 {F : List Gate} (p : Valid F) (f : Zones.feeds (MC.Cut.book 7 (stage F))) :
    34 + over F ≤ (F.filter charged).length := by
  obtain ⟨a,b,ab,na,nb,ea,eb,fa,fb,ma,mb⟩ := feedPair _ f
  obtain ⟨x,hx,ex⟩ := recoverNib fa ma
  obtain ⟨y,hy,ey⟩ := recoverNib fb mb
  subst a b
  have w := (stageInfo p.fr).2.1
  obtain ⟨A,l,t,s,d⟩ := tenHigh p (w hx) (w hy) (stageOff p hx na) (stageOff p hy nb)
    na nb ea eb ab
  exact inactive34 p A (by omega) t s d

theorem feed34 {P : Bundle.Plan} (p : Valid P.root) (_v : Bundle.Valid P)
    (_t : Bundle.totalCost P ≤ 88) (f : Zones.feeds (Bundle.W P 7)) :
    34 + over P.root ≤ (P.root.filter charged).length :=
  stageFeed34 p f

end MC.Cut.Strip.Fold.Triad.Exterior
