import CrossBounds
import MultiExtra
import StageLast
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
private theorem account (A B P U V W : Gate → Bool)
    (d : ∀ g ∈ F, A g → B g → False)
    (y : ∀ g, A g ∨ B g → P g ∨ U g ∨ V g ∨ W g) :
    (F.filter A).length + (F.filter B).length ≤
      (F.filter P).length + (F.filter U).length + (F.filter V).length + (F.filter W).length := by
  induction F with
  | nil => simp
  | cons g F ih =>
    have i := ih (fun x m => d x (List.mem_cons_of_mem g m))
    have j := d g List.mem_cons_self
    have k := y g
    simp only [List.filter_cons]
    grind only [List.length_cons]

theorem bill015 (p : Valid F) (h : affected F ⊆ [2,3,6])
    (ex : ∀ g ∈ F, activePair 2 3 g → active 6 g → False) :
    kept F + Bundle.size (plan F) 0 + Bundle.size (plan F) 1 + Bundle.size (plan F) 5 + 43 ≤
      F.length + Joint.paid F 2 + Joint.paid F 3 + Joint.paid F 6 := by
  let P := fun g : Gate => (activePair 2 3 g || active 6 g) && !(stage F).contains (val g)
  have s : [0,1,5] ⊆ positions := by decide
  have c := cleanOf F s h (by decide)
  have b := separate p s (by decide) c P (by
    intro g m q
    obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp q
    have v : val g ∉ stage F := by simpa using e
    rintro (x|⟨i,a,u⟩)
    · exact v x
    have y := inside p s c m a u
    have z := (show ∀ j ∈ [0,1,5], Lens.window j &&& (stripe 2 ||| stripe 3 ||| stripe 6) = 0 by
      native_decide) i a
    unfold seeAt at y
    simp only [activePair,active,Bool.or_eq_true,bne_iff_ne] at d
    bv_decide)
  have cnt := account (activePair 2 3) (active 6) P (Joint.used (stage F) 2)
      (Joint.used (stage F) 3) (Joint.used (stage F) 6) ex (by
    intro g a
    by_cases u : val g ∈ stage F
    · right
      have r := List.contains_iff_mem.mpr u
      rcases a with q|q
      · rcases Bool.or_eq_true_iff.mp q with t|t
        · exact .inl (Bool.and_eq_true_iff.mpr ⟨r,t⟩)
        exact .inr (.inl (Bool.and_eq_true_iff.mpr ⟨r,t⟩))
      exact .inr (.inr (Bool.and_eq_true_iff.mpr ⟨r,q⟩))
    exact .inl (Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr a, by simpa using u⟩))
  have l := planSize F [0,1,5]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at b l
  have x := Multi.adjacent (i:=2) p (by decide)
  rw [Multi.pair_eq,show (2+1)%8=3 by decide,show Multi.requirement 2=28 by decide] at x
  have y := activeBound p (k:=6) (by decide)
  unfold Joint.paid
  omega

theorem last36 (p : Valid F) (h : affected F ⊆ [2,3,6]) : 78 ≤ F.length := by
  have a := bill0157 p h
  have n : Multi.involved 2 = activePair 2 3 := by rw [Multi.pair_eq]
  by_cases z : ∃ g ∈ F, activePair 2 3 g ∧ active 6 g
  · obtain ⟨g,m,x,y⟩ := z
    have q := Multi.extra6 p g m (n.symm ▸ x) y
    rw [n] at q
    have t := Bundle.Stage.clean0157 (validPlan p)
    change 45 + Joint.paid F 2 + Joint.paid F 3 + _ + _ ≤ kept F + _ + _ + _ + _ at t
    omega
  have x := Multi.adjacent (i:=2) p (by decide)
  rw [n,show Multi.requirement 2=28 by decide] at x
  apply Bundle.Stage.cross36 (validPlan p) _ (bill015 p h (fun g m a b => z ⟨g,m,a,b⟩))
  change kept F + _ + _ + _ + _ + 32 ≤ F.length + Joint.paid F 2 + Joint.paid F 3
  omega
end
end MC.Cut.Strip.Fold.Triad.Physical
