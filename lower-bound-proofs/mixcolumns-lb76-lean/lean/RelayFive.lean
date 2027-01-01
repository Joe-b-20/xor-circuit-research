import RelayCredit
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}
open Classical
theorem skipStage (p : Valid F) (h : wellFormed G) (sub : G ⊆ F)
    (a : ∀ x y, ρ (x ^^^ y) = ρ x ^^^ ρ y) (v : ∀ x ∈ stage F, singleLane (ρ x))
    (m : I ⊆ stage F) (b : Build [] P) (u : ∀ x ∈ I ++ inputs, ρ x ∈ top P) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ (∀ x ∈ wires G, x ∈ stage F → ρ x ∈ top Q) ∧
      Bundle.totalCost Q + (G.filter (fun g => I.contains (val g))).length ≤
      Bundle.totalCost P + (G.filter (fun g => (stage F).contains (val g))).length := by
  induction G with
  | nil =>
    exact ⟨P,b,List.Subset.refl _,fun _ l _ => u _ (List.mem_append_right _ l),by simp⟩
  | cons g G ih =>
    obtain ⟨⟨l,r⟩,w⟩ := wf_cons.mp h
    obtain ⟨k,d⟩ := List.cons_subset.mp sub
    obtain ⟨R,c,z,y,t⟩ := ih w d
    simp only [List.filter_cons]
    by_cases j : val g ∈ stage F
    case neg =>
      simp only [if_neg (mt List.contains_iff_mem.mp j),if_neg (fun y => j (m (List.contains_iff_mem.mp y)))]
      refine ⟨R,c,z,?_,t⟩
      intro x l' n
      rcases List.mem_cons.mp l' with rfl|o
      · contradiction
      exact y _ o n
    rw [if_pos (List.contains_iff_mem.mpr j),List.length_cons]
    by_cases same : (val g) ∈ I
    · rw [if_pos (List.contains_iff_mem.mpr same),List.length_cons]
      refine ⟨R,c,z,?_,by omega⟩
      intro x l' n
      rcases List.mem_cons.mp l' with rfl|o
      · exact z (u _ (List.mem_append_left _ same))
      exact y _ o n
    obtain ⟨li,ri⟩ := (stageInfo p.fr).2.2.2.1 _ k j
    have eq : ρ (val g) = ρ g.1 ^^^ ρ g.2 := a _ _
    have s := v _ j;rw [eq] at s
    obtain ⟨Q,c1,o,g1,cost⟩ := c.extendBase (y _ l li) (y _ r ri) s
    rw [if_neg (mt List.contains_iff_mem.mp same)]
    refine ⟨Q,c1,fun _ l => o.base (z l),?_,by omega⟩
    intro x l' n
    rcases List.mem_cons.mp l' with rfl|i
    · rwa [eq]
    exact o.base (y _ i n)

/-- Replacing at most three helpers at once pays for the transformed
inputs and preserves the original correction mask. -/
theorem five (p : Valid F) (s : t ∈ positions) (l : localTo t T)
    (m : T ∈ stage F) (nz : T ≠ 0) :
    ∃ f : Nib, dot f (nib t T) ∧ ∃ P, Build [] P ∧ T ∈ top P ∧
      Images F P (project t T f) ∧ globalCost false f = 5 ∧ Bundle.totalCost P ≤ kept F := by
  obtain ⟨f,d,g,K,n,h,v,P,b,y,w,c⟩ := pickMenu p s l m nz
  obtain ⟨Q,e,inc,u,k⟩ := skipStage p p.ok.1 (List.Subset.refl _) (add t T f)
    (stagePure p s l f) h b w
  have cap : K ⊆ (F.filter (fun g => K.contains (val g))).map val := by
    intro x z
    obtain ⟨j,a,rfl⟩ := List.mem_map.mp (v z)
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨a,List.contains_iff_mem.mpr z⟩)
  have := subLen n cap;rw [List.length_map] at this
  exact ⟨f,d,Q,e,inc y,fun _ q => u _ ((stageInfo p.fr).2.1 q) q,g,by unfold kept;omega⟩

end
end MC.Cut.Strip.Fold
