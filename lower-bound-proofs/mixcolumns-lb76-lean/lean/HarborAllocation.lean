import HarborErase
namespace MC.Cut.Strip.Harbor
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}
variable {l : Nat}
variable {Q : Bundle.Plan} {ρ : Mask → Mask} {E : Nat → Mask → Prop} {B : Nat → Nat}

theorem Build.given (b : Build F P) (e : Edit F ρ) (u : x ∈ stage F) :
    Have F P x (ρ x) := by
  rw [e.stable _ u];exact .base (List.mem_cons_of_mem _ (b.cover u))

theorem Edit.next (p : Valid F) (e : Edit F ρ) (b : Build F P) (m : g ∈ F)
    (n : val g ∉ stage F)
    (l : Have F P g.1 (ρ g.1)) (h : Have F P g.2 (ρ g.2)) :
    ∃ Q, Build F Q ∧ Extends P Q ∧ Have F Q (val g) (ρ (val g)) ∧
      Bundle.totalCost Q + (if removed F ρ g then 1 else 0) ≤ Bundle.totalCost P + 1 := by
  have a (x) (k : Have F P x (ρ x)) (d : ∀ i ∈ positions, usedAt F i (val g) → usedAt F i x) :
      Have F P (val g) (arm F ρ g x) := by
    unfold arm;split
    · exact .base List.mem_cons_self
    exact k.sub d
  have u := a _ l fun _ s v => (p.closed _ m _ s v).1
  have v := a _ h fun _ s v => (p.closed _ m _ s v).2
  have eq := e.rule _ m n
  by_cases o : removed F ρ g
  · refine ⟨P,b,stays _,?_,by simp [o]⟩
    rcases (of_decide_eq_true o).2 with d|d|d|d|d
    · rw [d];exact .base List.mem_cons_self
    · exact .base (List.mem_cons_of_mem _ (b.cover d))
    · simpa [eq,join,d] using v
    · simpa [eq,join,d] using u
    exact ⟨fun i s y => (d ⟨i,s,y⟩).elim,fun i s _ _ y _ _ => (d ⟨i,s,y⟩).elim⟩
  have f := e.fits p (tailVal (List.mem_map_of_mem m)) n
  rw [eq] at f ⊢
  obtain ⟨Q,w,z,c,t⟩ := b.step u v f
  exact ⟨Q,w,z,c,by rw [if_neg o,Nat.add_zero];exact t⟩

theorem Edit.prefix (p : Valid F) (e : Edit F ρ) (w : wellFormed G) (sub : G ⊆ F) :
    ∃ P, Build F P ∧ (∀ x ∈ wires G, Have F P x (ρ x)) ∧
    Bundle.totalCost P + (G.filter (removed F ρ)).length +
      (G.filter (fun g => (stage F).contains (val g))).length ≤ kept F + G.length := by
  induction G with
  | nil =>
    obtain ⟨P,b,z⟩ := beginBuild p
    exact ⟨P,b,fun _ m => b.given e ((stageInfo p.fr).1 m),z⟩
  | cons g G ih =>
    obtain ⟨⟨u,v⟩,o⟩ := wf_cons.mp w
    obtain ⟨m,s⟩ := List.cons_subset.mp sub
    obtain ⟨P,b,a,d⟩ := ih o s
    rw [List.filter_cons,List.filter_cons,List.length_cons]
    by_cases n : val g ∈ stage F
    · have y : ¬removed F ρ g := by simp [removed,n]
      refine ⟨P,b,?_,?_⟩
      · intro x z;rcases List.mem_cons.mp z with rfl|z
        · exact b.given e n
        exact a _ z
      rw [if_neg y,if_pos (List.contains_iff_mem.mpr n),List.length_cons];omega
    obtain ⟨Q,c,h,k,z⟩ := e.next p b m n (a _ u) (a _ v)
    refine ⟨Q,c,?_,?_⟩
    · intro x f;rcases List.mem_cons.mp f with rfl|f
      · exact k
      exact (a _ f).more h
    rw [if_neg (fun y => n (List.contains_iff_mem.mp y))]
    split <;> rename_i y <;> simp only [y,↓reduceIte,List.length_cons] at z ⊢ <;> omega

theorem Edit.allocation (p : Valid F) (e : Edit F ρ) :
    ∃ P, Build F P ∧ (∀ x ∈ wires F, Have F P x (ρ x)) ∧
    Bundle.totalCost P + savings F ρ ≤ F.length := by
  obtain ⟨P,b,w,h⟩ := e.prefix p p.ok.1 (List.Subset.refl _)
  change Bundle.totalCost P + savings F ρ + kept F ≤ kept F + F.length at h
  exact ⟨P,b,w,by omega⟩

end
end MC.Cut.Strip.Harbor
