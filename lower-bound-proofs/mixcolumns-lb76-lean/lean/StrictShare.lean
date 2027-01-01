import ExchangeLaw
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
/-- A shared physical gate incident to the selected family. -/
def coupled (F : List Gate) (B : Nat → Bool) :=
  ∃ r ∈ blocks, B r ∧ ∃ s ∈ blocks, s ≠ r ∧ ∃ g ∈ cone F r, g ∈ cone F s

theorem noWaste (p : Least F) (m : g ∈ F) :
    val g ∈ stage F ∨ ∃ r ∈ blocks, sees F r g := by
  let B := fun _ : Nat => false
  have a := (exchange (D:=cone F) (B:=B) p (fun r _ _ => coneOK p.valid r)).1
  have z : bill B (cone F) = 0 := by simp [bill,B,blocks]
  have t : (outside F B).length ≤ F.length := List.length_filter_le _ _
  unfold alone at a
  have e : outside F B = F := List.Sublist.eq_of_length List.filter_sublist (by omega)
  have b : g ∈ outside F B := e.symm ▸ m
  rcases of_decide_eq_true (List.mem_filter.mp b).2 with u|⟨i,s,_,w⟩
  · exact .inl u
  by_cases c : val g ∈ stage F
  · exact .inl c
  exact .inr ⟨block i,blockMem s,decide_eq_true ⟨c,i,s,by simp,w⟩⟩

theorem seenPlace : sees F r g ↔ ∃ i ∈ usesAt F g, block i = r := by
  constructor
  · intro v
    obtain ⟨n,i,s,z,u⟩ := of_decide_eq_true v
    exact ⟨_,Lens.charged s (decide_eq_true (.inl u)) n,
       (blockPlace _ _ i).trans (beq_iff_eq.mp z)⟩
  rintro ⟨i,s,e⟩
  obtain ⟨j,t,a,b⟩ := placeOf s
  exact decide_eq_true ⟨nonstage s,j,t,beq_iff_eq.mpr (by rw [←b,blockPlace] at e;exact e),a⟩

theorem allUsed (p : Least F) : Routes.absent F = 0 := by
  unfold Routes.absent
  apply zeros
  intro n h
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp h
  rcases noWaste p m with e|⟨r,_,a⟩
  · simp [weightAt,retained,e]
  obtain ⟨i,s,_⟩ := seenPlace.mp a
  have := List.length_pos_of_mem s
  unfold weightAt;omega

def selectedAt (F : List Gate) (B : Nat → Bool) (g : Gate) :=
  (blocks.filter B).filter (fun r => sees F r g)

theorem countStep (F G : List Gate) (B : Nat → Bool) (g : Gate) :
    ((blocks.filter B).map fun r => ((g::G).filter (sees F r)).length).sum =
    (selectedAt F B g).length + ((blocks.filter B).map fun r => (G.filter (sees F r)).length).sum := by
  unfold selectedAt
  generalize blocks.filter B = L
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,List.filter_cons,List.filter_cons]
    cases sees F i g <;> simp <;> omega

def multi (F : List Gate) (B : Nat → Bool) (g : Gate) :=
  ∃ r ∈ blocks, B r ∧ sees F r g ∧ ∃ s ∈ blocks, s ≠ r ∧ sees F s g

theorem point (p : Least F) (m : g ∈ F) (B : Nat → Bool) :
    1 + (if multi F B g then 1 else 0) ≤
      (if wanted F (fun r => !B r) g then 1 else 0) + (selectedAt F B g).length := by
  have member (i) (s : i ∈ blocks) (v : sees F i g) :
      wanted F (fun r => !B r) g ∨ i ∈ selectedAt F B g := by
    by_cases b : B i
    · exact .inr (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨s,b⟩,v⟩)
    obtain ⟨_,j,t,d,u⟩ := of_decide_eq_true v
    exact .inl (decide_eq_true (.inr ⟨j,t,by simp [beq_iff_eq.mp d,b],u⟩))
  by_cases c : multi F B g
  · rw [if_pos c]
    obtain ⟨r,s,b,v,j,t,n,w⟩ := c
    have h : r ∈ selectedAt F B g := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨s,b⟩,v⟩
    rcases member j t w with a|a
    · rw [if_pos a];have := List.length_pos_of_mem h;omega
    have : 1 < (selectedAt F B g).length := Nat.lt_of_not_ge (fun o => n (Lens.uniq o a h))
    omega
  rw [if_neg c]
  rcases noWaste p m with z|⟨i,d,v⟩
  · rw [if_pos (show wanted F (fun r => !B r) g from decide_eq_true (.inl z))];omega
  rcases member i d v with a|a
  · rw [if_pos a];omega
  have := List.length_pos_of_mem a;omega

theorem incident (p : Least F) (B : Nat → Bool) :
    alone F B + (F.filter (fun g => decide (multi F B g))).length ≤ bill B (cone F) := by
  have t (G : List Gate) (s : G ⊆ F) :
      G.length + (G.filter (fun g => decide (multi F B g))).length ≤
      (G.filter (wanted F (fun r => !B r))).length +
      ((blocks.filter B).map fun r => (G.filter (sees F r)).length).sum := by
    induction G with
    | nil => simp
    | cons g G ih =>
      obtain ⟨m,b⟩ := List.cons_subset.mp s
      have := ih b
      have q := point p m B
      rw [countStep,List.length_cons,List.filter_cons,List.filter_cons]
      simp only [decide_eq_true_eq]
      by_cases c : multi F B g <;> by_cases d : wanted F (fun r => !B r) g <;> simp [c,d] at q ⊢ <;> omega
  have a := t F (List.Subset.refl _)
  have y := List.length_filter_le (wanted F (fun i => !B i)) F
  unfold alone outside bill cone
  omega

theorem strictCost {D : Nat → List Gate} (p : Least F) (w : Offers F B D) (h : coupled F B) :
    alone F B < bill B D := by
  obtain ⟨r,v,b,s,t,n,g,x,y⟩ := h
  have z : g ∈ F.filter (fun g => decide (multi F B g)) :=
    List.mem_filter.mpr ⟨(List.mem_filter.mp x).1,decide_eq_true
      ⟨r,v,b,(List.mem_filter.mp x).2,s,t,n,(List.mem_filter.mp y).2⟩⟩
  have := List.length_pos_of_mem z
  have := incident p B
  exact Nat.lt_of_not_ge (fun a => by have := (exchange p w).2 a;omega)
#print axioms strictCost
end
end MC.Cut.Strip.Fold.Triad.Core
