import SeparatedStripes
import QuietFive
import ExactProjection

namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
open Bundle.Stage
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

/-- If a clean private window misses all three stripes then only a stage
gate could be double-counted. Each such gate has a stage payment. -/
theorem outsideThree (p : Valid F) (i j k : Nat) {C : List Nat} (s : C ⊆ positions) (n : C.Nodup)
    (c : Clean F C) (z : ∀ pos ∈ C, Lens.window pos &&& (stripe i ||| stripe j ||| stripe k) = 0) :
    kept F + (C.map (Bundle.size (Lens.plan F))).sum +
      (F.filter (MC.Peel.active (stripe i ||| stripe j ||| stripe k))).length ≤
      F.length + Joint.paid F i + Joint.paid F j + Joint.paid F k := by
  let T := fun g : Gate => val g &&& (stripe i ||| stripe j ||| stripe k) != 0
  let P := fun g => T g && !(stage F).contains (val g)
  have b := separate p s n c P (by
    intro g m y
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp y
    have o : val g ∉ stage F := by simpa using v
    rintro (w|⟨pos,a,q⟩)
    · exact o w
    have t := inside p s c m a q
    have dj := z _ a
    unfold seeAt at t
    exact bne_iff_ne.mp u (by bv_decide))
  have r (G : List Gate) : (G.filter T).length ≤ (G.filter P).length +
      (G.filter (Joint.used (stage F) i)).length +
      (G.filter (Joint.used (stage F) j)).length +
      (G.filter (Joint.used (stage F) k)).length := by
    induction G with
    | nil => simp
    | cons g G ih =>
      have h : T g → P g ∨ Joint.used (stage F) i g ∨ Joint.used (stage F) j g ∨
          Joint.used (stage F) k g := by
        intro y
        by_cases q : (stage F).contains (val g)
        · simp only [Joint.used,q,Bool.true_and,bne_iff_ne]
          right
          have a := bne_iff_ne.mp y
          bv_decide
        exact .inl (Bool.and_eq_true_iff.mpr ⟨y,by simpa using q⟩)
      simp only [List.filter_cons]
      grind only [List.length_cons]
  have u := r F
  change kept F + _ + (F.filter T).length ≤ _
  have := planSize F C
  unfold Joint.paid
  omega

/-- For the affected set {3,5,6}, the two disjoint physical charges reach
    36 and 44. The same argument applies to every subset. -/
theorem clean0127cost (p : Valid F) (c : Clean F [0,1,2,7]) :
    80 + Bundle.Stage.spare (plan F) 6 ≤ F.length := by
  have q := outsideThree p 3 4 5 (by decide) (by decide) c (by decide)
  have a : 36 ≤ (F.filter (MC.Peel.active (stripe 3 ||| stripe 4 ||| stripe 5))).length :=
    MC.Peel.triple36 p.ok
  have t := Bundle.Stage.clean0127 (Lens.validPlan p)
  change 44 + Joint.paid F 3 + Joint.paid F 4 + Joint.paid F 5 + _ ≤ kept F + _ + _ + _ + _ at t
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at q
  omega

theorem last356 (p : Valid F) (sub : affected F ⊆ [3,5,6]) : 80 ≤ F.length := by
  have := clean0127cost p (cleanOf F (by decide) sub (by decide))
  omega

theorem last235cost (p : Valid F) (sub : affected F ⊆ [2,3,5]) : 79 ≤ F.length := by
  have b := bill235 p sub
  have a : 36 ≤ (F.filter (fun g => val g &&& (stripe 2 ||| stripe 3 ||| stripe 4) != 0)).length :=
    MC.Peel.triples p.ok 2 (by decide)
  omega

theorem clean347 (p : Valid F) (c : Clean F [3,4,7]) :
    37 + (F.filter (MC.Peel.active (MC.Peel.pair 0 ||| stripe 5))).length ≤ F.length := by
  have q := outsideThree p 0 1 5 (by decide) (by decide) c (by decide)
  have t := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at t
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at q t
  have v := Lens.validPlan p
  have u := (Bundle.Stage.midCost v).1
  have j : 12 ≤ blockCost (plan F) 7 + gain (plan F) 6 := (linkCost v (i:=7) (by decide)).2.1
  have z : gain (plan F) 6 ≤ Joint.paid F 6 := (Bundle.Stage.charge v (i:=6) (by decide)).1
  change 25 ≤ Bundle.size (plan F) 3 + Joint.paid F 3 + (Bundle.size (plan F) 4 + Joint.paid F 4) at u
  change 12 ≤ Bundle.size (plan F) 7 + Joint.paid F 7 + gain (plan F) 6 at j
  rw [show MC.Peel.pair 0 = stripe 0 ||| stripe 1 from rfl]
  omega

theorem last0256 (p : Valid F) (sub : affected F ⊆ [0,2,5,6]) : 77 ≤ F.length := by
  have := clean347 p (cleanOf F (by decide) sub (by decide))
  have := MC.Peel.support015 p.ok
  omega

end
end MC.Cut.Strip.Fold.Triad.Physical
