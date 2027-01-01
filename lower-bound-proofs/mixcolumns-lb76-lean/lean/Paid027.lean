import Eight
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat}

/-- Even one stage payment on 7 raises both clean-region prices. -/
theorem seamHigh (p : Valid F) (z : 1 ≤ Joint.paid F.root 7) :
    38 + Joint.paid F.root 0 + Joint.paid F.root 1 + Joint.paid F.root 6 ≤
      Joint.kept F.root + size F 3 + size F 4 + size F 5 ∧
    48 + Joint.paid F.root 0 + Joint.paid F.root 1 ≤
      Joint.kept F.root + size F 3 + size F 4 + size F 5 + size F 6 := by
  have a := (linkCost p (i:=5) (by decide)).1
  have b := (linkCost p (i:=6) (by decide)).1
  have c : 28 ≤ blockCost F 3 + Joint.paid F.root 2 + Joint.paid F.root 7 := by
    obtain ⟨u,_,v⟩ := midCost p
    by_cases t : 3 ≤ Joint.paid F.root 7
    · omega
    have n : ¬feeds (W F 7) := by intro h;have := (charge p (i:=7) (by decide)).2.1 h;omega
    have l : late F 7 = 0 := by
      apply Classical.byContradiction;intro d
      have := (stepCharge p (i:=7) (by decide)).1 d;omega
    have := v n l
    have e : gain F 2 ≤ Joint.paid F.root 2 := (charge p (i:=2) (by decide)).1
    omega
  have s := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at s
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at s
  simp [blockCost,unitCost] at a b c
  constructor <;> omega

end
end MC.Cut.Strip.Bundle.Stage
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
private theorem countSeparated (A B P U V W : Gate → Bool)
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

theorem bill345For027 (p : Valid F) (h : affected F ⊆ [0,2,7])
    (ex : ∀ g ∈ F, activePair 0 1 g → active 6 g → False) :
    kept F + Bundle.size (plan F) 3 + Bundle.size (plan F) 4 + Bundle.size (plan F) 5 + 40 ≤
      F.length + Joint.paid F 0 + Joint.paid F 1 + Joint.paid F 6 := by
  let P := fun g : Gate => (activePair 0 1 g || active 6 g) && !(stage F).contains (val g)
  have s : [3,4,5] ⊆ positions := by decide
  have c := cleanOf F s h (by decide)
  have b := separate p s (by decide) c P (by
    intro g m q
    obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp q
    have v : val g ∉ stage F := by simpa using e
    rintro (x|⟨i,a,u⟩)
    · exact v x
    have y := inside p s c m a u
    have z := (show ∀ j ∈ [3,4,5], Lens.window j &&& (stripe 0 ||| stripe 1 ||| stripe 6) = 0 by
      native_decide) i a
    unfold seeAt at y
    simp only [activePair,active,Bool.or_eq_true,bne_iff_ne] at d
    bv_decide)
  have cnt := countSeparated (activePair 0 1) (active 6) P (Joint.used (stage F) 0)
      (Joint.used (stage F) 1) (Joint.used (stage F) 6) ex (by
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
  have l := planSize F [3,4,5]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at b l
  have x := Multi.adjacent (i:=0) p (by decide)
  rw [Multi.pair_eq,show (0+1)%8=1 by decide,show Multi.requirement 0=25 by decide] at x
  have y := activeBound p (k:=6) (by decide)
  unfold Joint.paid
  omega



/-- A stripe 6 overlap costs the 26th active gate on pair 0-1.
    Without overlap, all fifteen active gates of stripe 6 count separately. -/
theorem paid027 (p : Valid F) (h : affected F ⊆ [0,2,7]) (z : 1 ≤ Joint.paid F 7) :
    78 ≤ F.length := by
  obtain ⟨u,v⟩ := Bundle.Stage.seamHigh (validPlan p) z
  simp only [show (plan F).root = F from rfl] at u v
  by_cases x : ∃ g ∈ F, activePair 0 1 g ∧ active 6 g
  · obtain ⟨g,m,a,b⟩ := x
    have s : [3,4,5,6] ⊆ positions := by decide
    have q := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[7])
      (by decide) (by native_decide) (by decide) 0 1 (by native_decide) (by native_decide)
    have n : Multi.involved 0 = activePair 0 1 := by rw [Multi.pair_eq]
    have d := Multi.extra06 p g m (n.symm ▸ a) b
    rw [n] at d
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      if_neg (by decide : (1:Nat) ≠ 0),Nat.add_zero] at q
    omega
  have d := bill345For027 p h (fun g m a b => x ⟨g,m,a,b⟩)
  omega

#print axioms paid027
end
end MC.Cut.Strip.Fold.Triad.Physical
