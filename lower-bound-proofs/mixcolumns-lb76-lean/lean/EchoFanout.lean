import EchoCut
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

def uses (T : Mask) (g : Gate) : Bool := T == g.1 || T == g.2
def cutHere (T : Mask) (f : Flag) (g : Gate) := uses T g && clash f g
def costHere (T : Mask) (f : Flag) (g : Gate) := !uses T g && clash f g

theorem bypass (u : T ∈ I) (e : ∀ x ∈ I, f x = false)
    (w : containsAll I (g::F)) (m : cutHere T f g) : duplicate I T f g F := by
  obtain ⟨v,n⟩ := Bool.and_eq_true_iff.mp m
  have h := eval g T f
  dsimp only at h;rw [if_pos n] at h
  unfold duplicate
  rw [←h]
  have t : movedBy T f T = T := by simp [movedBy,e _ u]
  rcases Bool.or_eq_true_iff.mp v with l|r
  · rw [←beq_iff_eq.mp l,t]
    have a := onShelf e w.2.1 T
    rw [show val (T,movedBy T f g.2) ^^^ T = movedBy T f g.2 by simp only [val];bv_decide];exact a
  rw [←beq_iff_eq.mp r,t]
  have a := onShelf e w.1 T
  rw [show val (movedBy T f g.1,T) ^^^ T = movedBy T f g.1 by simp only [val];bv_decide];exact a

theorem gateCounts (u : T ∈ I) (e : ∀ x ∈ I, f x = false) (w : containsAll I F) :
    (F.filter (cutHere T f)).length ≤ num (duplicate I T f) F ∧
    num (hard I T f) F ≤ (F.filter (costHere T f)).length := by
  rw [←constantNum,←constantNum]
  induction F with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons g F ih =>
    obtain ⟨a,b⟩ := ih w.2.2
    have h (z : hard I T f g F) : costHere T f g := by
      have y : clash f g := by
        apply Classical.byContradiction;intro n
        have l := eval g T f;dsimp only at l;rw [if_neg n] at l
        exact z.2 ⟨_,onShelf e w.1 T,onShelf e w.2.1 T,l⟩
      have k : ¬uses T g := fun v => z.1 (bypass u e w (Bool.and_eq_true_iff.mpr ⟨v,y⟩))
      simp [costHere,k,y]
    simp only [num]
    constructor
    · apply Nat.add_le_add _ a
      by_cases m : cutHere T f g
      · simp [m,bypass u e w m]
      simp [m]
    apply Nat.add_le_add _ b
    by_cases m : hard I T f g F
    · simp [m,h m]
    simp [m]

/-- A particular subset of consumers may be bypassed even if all the
other uses of the same wire are kept. Each ordinary injection costs one. -/
theorem fanout (s : Stable (F++G)) (p : Computes (F++G)) (u : T ∈ wires G)
    (e : ∀ x ∈ wires G, f x = false) :
    (F.filter (cutHere T f)).length ≤ (F.filter (costHere T f)).length + wt outputs f := by
  obtain ⟨a,b⟩ := gateCounts u e (joinValid.mp p.1).2
  have h := s F G rfl T u f e
  have o : outputs ⊆ F.map val ++ wires G := by rw [←joinStock];exact fun _ m => p.2 _ m
  have y := missingWt e o T
  omega

theorem independent (s : Stable (F++G)) (p : Valid (F++G)) (u : T ∈ wires G)
    (d : Flag) : ∃ f, Linked (wires G) silent F silent d f ∧
      (F.filter (fun g => uses T g && d (val g))).length ≤
      (F.filter (fun g => !uses T g && d (val g))).length + wt outputs f := by
  obtain ⟨f,l⟩ := realise (wires G) silent silent d p.ok.1 p.fr
  have z : Linked (wires G) silent F silent d f := l.sub (fun _ m => List.mem_append_left _ m)
  have h := fanout s p.ok u z.init
  have x : ((F.map val) ++ wires G).Nodup := by rw [←joinStock];exact wiresND p.fr
  have y (g) (m : g ∈ F) : clash f g = d (val g) := z.change m
    (fun n => (List.nodup_append.mp x).2.2 _ (List.mem_map_of_mem m) _ n rfl) rfl
  refine ⟨f,z,?_⟩
  rw [show F.filter (fun g => uses T g && d (val g)) = F.filter (cutHere T f)
        from List.filter_congr (fun g m => by rw [cutHere,y _ m]),
      show F.filter (fun g => !uses T g && d (val g)) = F.filter (costHere T f)
        from List.filter_congr (fun g m => by rw [costHere,y _ m])]
  exact h

end
end MC.Cut.Strip.Echo
