import LostFirst
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}

/-- A list of distinct contacts whose high labels agree with one linear
    map can be removed in a single projection to the opposite side.
    No independence assumption is needed if this agreement is given. -/
theorem pureFit (p : Valid F) (s : Triple.Pair i j) (L : List Gate) (W : Gate → Mask)
    (sub : L ⊆ F) (nd : L.Nodup)
    (cond : ∀ g ∈ L, Triple.helper g ∧ nib j (val g) ≠ 0 ∧ (W g = g.1 ∨ W g = g.2) ∧ nib j (W g) = 0)
    (fit : ∃ f : Nib → Nib, (f 0 = 0 ∧ ∀ x y, f (x ^^^ y) = f x ^^^ f y) ∧
      ∀ g ∈ L, f (nib i (W g)) = nib 7 (W g)) :
    5 + L.length + (P F i j).length ≤ (F.filter Triple.helper).length := by
  obtain ⟨f,l,agrees⟩ := fit
  obtain ⟨B,n,c,k⟩ := LostFirst.eraseFit p (i:=j) (j:=i) (s.symm.imp And.symm And.symm) f l
  have lost (g : Gate) (m : g ∈ L) : ¬B g := by
    obtain ⟨_,_,a,b⟩ := cond g m
    exact k g _ a b (agrees g m)
  let A : Gate → Bool := fun g => decide (g ∈ L)
  have d : L.length ≤ (F.filter A).length :=
    subLen nd (fun _ m => List.mem_filter.mpr ⟨sub m,decide_eq_true m⟩)
  have t (G : List Gate) : (G.filter B).length + (G.filter A).length +
      (G.filter (pureHelper i j)).length ≤ (G.filter Triple.helper).length := by
    induction G with
    | nil => simp
    | cons e G ih =>
      have bp : B e → Triple.helper e ∧ nib j (val e) ≠ 0 := c e
      have ap : A e → Triple.helper e ∧ nib j (val e) ≠ 0 ∧ ¬B e := by
        intro a
        have m := of_decide_eq_true a
        exact ⟨(cond e m).1,(cond e m).2.1,lost e m⟩
      have z : pureHelper i j e → Triple.helper e ∧ nib j (val e) = 0 := by
        intro u
        obtain ⟨w,r⟩ := Bool.and_eq_true_iff.mp u
        have y : ¬Triple.terminal e := fun q => Triple.disjoint i (s.imp And.left And.left) q w
        have h := (Bool.and_eq_true_iff.mp w).1
        exact ⟨by simp [Triple.helper,h,y],beq_iff_eq.mp r⟩
      rw [List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  rw [P,List.length_map]
  have := t F
  omega

end
end MC.Cut.Strip.Fold.Triad.TwoGap
